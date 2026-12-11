import SmallCapsInput
import SmallCapsFill
import SmallCapsOutputWitness
import SmallCapsDispatch
import SmallCapsResourceFrontSize
import SmallCapsSoundBase
import Lvm6XIndOpen18

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)

attribute [local irreducible] semXIR lvRun cpsIR layeredFillTab

structure Descended (s : St) (h : List Ev) : Prop where
  inv : Inv s.M
  empty : s.o = #[]
  witness : HeapHolds s.M (pick6 (Whir.I6 P17) h)
  room : mem6 ≤ s.M.size

theorem descend_from_filled {SGood TGood : Hdr → Stack → Prop}
    {x : List UInt8} {h : List Ev} (good : G6 SGood TGood x h)
    (I : Array Word) (filled : St) (invF : Inv filled.M) (outF : filled.o = #[])
    (rows : RowsD filled.M h) (seg : FrontSeg filled.M h)
    (n0 : ∀ (cl : StackClaim6) (n : Nat) (b : Bool),
      (whirP cl).after (h.drop n) = some (.ret b) → n = ND)
    (hsz : 2^31 ≤ filled.M.size) :
    Descended (semXIR I descentBody filled) h := by
  obtain ⟨hx,hr⟩ := good
  obtain ⟨cl,ma,gw,tie⟩ := RG.mem_cands hr
  obtain ⟨n,_,h1,hs⟩ := gw openKey_P17
  have first := n0 cl n true h1
  rw [first] at hs
  have mach := mach_of I FDep cellsOK filled invF hsz _ _ (frontHeap rows seg)
  obtain ⟨U,hU,hA,hW,hRep,hI,hO⟩ := chainD I (LvD FDep) 67 bDep _ cl ma _ _ hs mach
  obtain ⟨y1,y2,y3⟩ := finOut FDep I _ U hRep hI (hO.trans outF)
    (by rw [lvRun_size]; exact hsz)
  have program : semXIR I descentBody filled = semXIR I finX (lvRun I (LvD FDep) filled 3) :=
    semXIR_descX6 I (LvD FDep) finX filled
  have witness : pick6 (Whir.I6 P17) h = decD U := pick6_eq_decD hx.1 tie ⟨hU,hA,hW⟩
  have same : (semXIR I finX (lvRun I (LvD FDep) filled 3)).M.size = filled.M.size :=
    (size_sem I finX _).trans (lvRun_size ..)
  have room : mem6 ≤ (semXIR I finX (lvRun I (LvD FDep) filled 3)).M.size := by
    rw [same]
    exact hsz
  rw [program]
  exact ⟨y1,y2,witness.symm ▸ y3,room⟩

theorem continue_from_fill {SGood TGood : Hdr → Stack → Prop}
    {x : List UInt8} {h : List Ev} (good : G6 SGood TGood x h)
    (I : Array Word) (F : XIR) (front : St) (room : mem6 ≤ front.M.size)
    (evidence :
      let filled := semXIR I F front
      Inv filled.M ∧ filled.o = #[] ∧
      (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd filled.M y = rd front.M y) ∧
      RowsD filled.M h ∧ FrontSeg filled.M h ∧
      ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = ND) :
    Descended (semXIR I descentBody (semXIR I F front)) h := by
  let filled := semXIR I F front
  have hsz : 2^31 ≤ filled.M.size := by
    change mem6 ≤ (semXIR I F front).M.size
    rw [size_sem I F front]
    exact room
  exact descend_from_filled good I filled evidence.1 evidence.2.1
    evidence.2.2.2.1 evidence.2.2.2.2.1 evidence.2.2.2.2.2 hsz

theorem resume_ready {Φ : Phases} (hPF : PhasesFollow Φ P17)
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {p raw : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : raw.size = 196096) (good : G6 SGood TGood x h)
    (front : St) (fi : Inv front.M) (fo : front.o = #[]) (ready : FrontReady front.M raw L)
    (room : mem6 ≤ front.M.size) :
    let I := (extractorInput c p L).toArray
    let filled := semXIR I layeredFill front
    let after := semXIR I descentBody filled
    Descended after h :=
  continue_from_fill good (extractorInput c p L).toArray layeredFill front room
    (fillFromReady hPF (qlen_whirAt hw) (π := p) ex hs front fi fo ready
      ((show 67108864 ≤ mem6 by decide).trans room))

end Multiproof.SmallCaps
