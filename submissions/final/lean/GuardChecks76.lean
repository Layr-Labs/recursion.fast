import GuardWf76
import GuardRead76
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Node.Asm
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
open Child76
private theorem no3 (s : Pins) (r : Tag) :
    Gsp.rowNoE3BH (read s r) = Gsp.rowNoE3BH (read blank r) := by
  cases r with
  | linear _ _ hi => cases hi <;> rfl
  | _ => rfl
private theorem no3_eq (s : Pins) (ly : Lay) (k e : Nat) (bs : List Batch) :
    Gsp.noE3BH (program s k e bs) ly = Gsp.noE3BH (program blank k e bs) ly := by
  simp only [Gsp.noE3BH,program,block,List.all_map,Function.comp_def,no3 s]
private theorem transfer (s : Pins) (ly : Lay) (k e : Nat) (bs : List Batch)
    (ok : Gsp.okBX ly (program blank k e bs) = true) :
    Gsp.okBX ly (program s k e bs) = true := by
  rw [Gsp.okBX_eq,Bool.and_eq_true] at ok ⊢
  exact ⟨layout s ly _ _ _ ok.1,ok.2⟩
def sigStatic := (beforeT ⟨nK,0⟩).1.2.2
private theorem sig_eq (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    sigOut76 a b = sigStatic := by
  rw [sigOut76,← before_ok a b ha hb]
  rfl
def checks (ly : Lay) : Bool :=
  let bs := assemble nK 0 codeT
  let q := program blank nK 0 bs
  Gsp.okBX ly q && wellFormed ⟨nK,0⟩ bs && (bs.all fun b => pairCheck b.2) &&
    Gsp.noE3BH q ly && readCheck ly && primaryCheck ly && constants76 ly &&
    bits76 sigStatic ly && aliases ly
attribute [local irreducible] codeT child readdChk6F assemble sigStatic
theorem checks_alias (ly : Lay) (h : checks ly = true) : aliases ly = true :=
  by simp only [checks,Bool.and_eq_true] at h; exact h.2
theorem checks_ok (ly : Lay) (h : checks ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    Child76.guarded a b ly = true := by
  have eq := code_ok a b ha hb
  rw [run_assemble] at eq
  simp only [checks,guarded,← eq,sig_eq a b ha hb,Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,_⟩ := h
  rw [no3_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨transfer _ _ _ _ _ h0,wellFormed_ok a b _ _ h1⟩,
    twins_ok _ _ _ _ h2⟩,h3⟩,readCheck_ok ly h4 a b ha hb⟩,h5⟩,h6⟩,h7⟩
end Trial.Entry.DynamicMatrix.Child.Shape
