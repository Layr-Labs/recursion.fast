import DynamicMatrix76Symbolic
import Disclosure76
import SparsePack008
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm.Q2
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.BitsS Lvm6.Node.Asm
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Packed674.Unified Packed674.Unified.Terminal
open Trial.Entry.DynamicMatrix.Child
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
def sigOut76 (a b : Array Nat) := (before a b ⟨nK,0⟩).1.2.2
def specs76 (so : SigOut) := sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4]
attribute [local irreducible] before DynamicMatrix.Child.code sigOut76 Replay.plan
def powers76 := powAnsOf plan
def primaryCheck (lay : Lay) : Bool :=
  decide (powers76.length ≤ lay.aux.length) &&
    (powers76.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2
theorem primaryCheck_sound {lay : Lay} (h : primaryCheck lay = true) :
    ∀ a ∈ powers76, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [primaryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩
def constants76 (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F plan Cost.layout)])
theorem constants76_sound {lay : Lay} (h : constants76 lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 plan Cost.layout)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1
def bits76 (so : SigOut) (lay : Lay) : Bool :=
  let aux := lay.aux.toArray
  let rows := bitsRowsOf (specs76 so)
  decide (powers76.length + 2 * rows.length ≤ lay.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powers76.length + 2 * ri.2
      let b1 := aux.getD k default
      let b2 := aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)
theorem bits76_sound {so : SigOut} {lay : Lay} (h : bits76 so lay = true) :
    ∀ S ∈ specs76 so, ∀ x < S.n,
      ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  simp only [bits76, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsOf (specs76 so) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsOf (specs76 so)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  simp only [Lvm.M3.toArray_getD] at hc
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powers76.length + 2 * i < lay.aux.length := by omega
  have hk2 : powers76.length + 2 * i + 1 < lay.aux.length := by omega
  refine ⟨blkBw (lay.aux.getD (powers76.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2
def instance76 (a b : Array Nat) (ly : Lay) : Lvm6.Ty.TInst6 :=
  { tiOf ly with Q := child a b }
def guarded (a b : Array Nat) (ly : Lay) : Bool :=
  let q := child a b
  Gsp.okBX ly q && Gsp.wfBH q && Gsp.twinsOkBH q && Gsp.noE3BH q ly &&
    readdChk6F (instance76 a b ly) && primaryCheck ly && constants76 ly &&
    bits76 (sigOut76 a b) ly
structure Satisfied76 (a b : Array Nat) (ly : Lay) (z : Nat → FK) : Prop where
  pow : ∀ u ∈ powAnsOf plan, ∃ bw, powBlk u.2 bw u.1 ∈ ly.aux
  cst : ly.cst = [(zC, [0]), (qtC, qltData6 plan Cost.layout)]
  bits : ∀ S ∈ specs76 (sigOut76 a b), ∀ x < S.n,
    ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux
  main : Ok (ctxOf (child a b)) (memOf ly z) (DynamicMatrix.Child.code a b) ⟨nK,0⟩
  rows : ∀ u ∈ ly.aux, ∀ r ∈ u.rows, ARowHolds ly z 0 r
theorem guarded_sound {a b : Array Nat} {ly : Lay} {z : Nat → FK} (h : guarded a b ly = true)
    (one : z ly.one = 1) (good : Lvm6.Ty.WiringRelE (child a b) ly z) : Satisfied76 a b ly z := by
  simp only [guarded,Gsp.okBX_eq,Gsp.wfBH_eq,Gsp.twinsOkBH_eq,Gsp.noE3BH_eq,
    readdChk6F_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lay,_⟩,wf⟩,twins⟩,scalar⟩,rd⟩,pow⟩,fixed⟩,bits⟩ := h
  have he := noE3B_sound scalar
  refine ⟨primaryCheck_sound pow, constants76_sound fixed, bits76_sound bits,?_,?_⟩
  · exact segs_of_wiringRelE (DynamicMatrix.Child.code a b) nK 0 (instance76 a b ly) z (by unfold instance76 child; rfl)
      lay (wfB_sound wf) (twinsOkB_sound twins) he rd one good
  · exact fun _ hb _ hr => blkRows_of_wiringRelE (instance76 a b ly) z lay he one good hb _ hr
end Trial.Entry.Child76
