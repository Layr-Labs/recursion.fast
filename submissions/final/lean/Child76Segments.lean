import SparsePack014
import Child76Arithmetic
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
def shape76 := Replay.cfg.shape
def capCursor := (stepPlan4 shape76.levels ⟨2,1,0,[],0⟩ (.cap4 0)).2
def treeCursor := (walkPlan4Sim shape76.levels capCursor [.D 44,.E 2]).2
def spongeCursor := (walkPlan4Sim shape76.levels treeCursor shape76.treePart).2
def linkCursor := (walkPlan4Sim shape76.levels spongeCursor spongeSlice).2
def typedCursor := (walkPlan4Sim shape76.levels linkCursor linkSlice).2
def ringCursor := (walkPlan4Sim shape76.levels typedCursor typedPart2).2
def openCursor := (walkPlan4Sim shape76.levels ringCursor (shape76.ringPart true)).2
def address (k : ℕ) := DynamicMatrix.Child.geometry.laneAt (iopen+k)
def row0 := Auth.openings.getD 0 default
def row1 := Auth.openings.getD 1 default
def firstRounds := rep4 7 [.E 4,.G 16,.D 1]
def lastRounds := rep4 6 [.E 4,.G 16,.D 1]
def lastSum := rep4 9 (rnd4 2 2)
def hiCursor := (walkPlan4Sim shape76.levels openCursor firstRounds).2
def cap1Cursor := (walkPlan4Sim shape76.levels hiCursor [.E 7,.B]).2
def oodCursor := (stepPlan4 shape76.levels cap1Cursor (.cap4 1)).2
def pos0Cursor := (walkPlan4Sim shape76.levels oodCursor [.D 30,.E 2]).2
def lamCursor := (stepPlan4 shape76.levels pos0Cursor (.pos 0 20)).2
def row0Cursor := (walkPlan4Sim shape76.levels lamCursor [.G 16]).2
def lastCursor := (stepPlan4 shape76.levels row0Cursor (.open4 0)).2
def scCursor := (walkPlan4Sim shape76.levels lastCursor lastRounds).2
def pos1Cursor := (walkPlan4Sim shape76.levels scCursor [.E 518,.B]).2
def row1Cursor := (stepPlan4 shape76.levels pos1Cursor (.pos 1 20)).2
def sumCursor := (stepPlan4 shape76.levels row1Cursor (.open4 1)).2
abbrev PrefixAligned : Prop :=
    (shape76.levels.getD 0 default).ht = 22 ∧ (shape76.levels.getD 0 default).leafB / 8 = 97 ∧
    spongePartD8 12 = spongeSlice ++ linkSlice ∧
    shape76.treePart.all isPlain4 = true ∧ shape76.treePart.filterMap toItem6 = Lvm6.QK.treeItems 18 ∧
    spongeSlice.all isPlain4 = true ∧ spongeSlice.filterMap toItem6 = spItemsD8 12 ∧
    linkSlice.all isPlain4 = true ∧ linkSlice.filterMap toItem6 = linkItems ∧
    typedPart2.all isPlain4 = true ∧ typedPart2.filterMap toItem6 = typedItems ∧
    (shape76.ringPart true).all isPlain4 = true ∧
    (shape76.ringPart true).filterMap toItem6 = [.B,.G 17,.D 32] ∧
    laneW4 plan capCursor = geo.laneAt 1 ∧ laneW4 plan treeCursor = geo.laneAt itree ∧
    laneW4 plan spongeCursor = geo.laneAt isp ∧
    laneW4 plan linkCursor = layEnd (spItemsD8 12) (geo.laneAt isp) ∧
    laneW4 plan typedCursor = geo.laneAt ity ∧ laneW4 plan ringCursor = geo.laneAt iring ∧
    laneW4 plan openCursor = geo.laneAt iopen
abbrev SuffixAligned : Prop :=
    row0.t = 31 ∧ row0.h = 22 ∧ row0.per = 5 ∧ row0.row = 776 ∧ row0.pd0 + 7 ≤ plan.length ∧
    1 ≤ row0.pd0 ∧ (plan.getD row0.pd0 default).len = 72 ∧
    (∀ i : Fin 7, 1 ≤ i.val → (plan.getD (row0.pd0+i.val) default).len = 32) ∧
    row1.t = 20 ∧ row1.h = 20 ∧ row1.per = 6 ∧ row1.row = 1024 ∧ row1.pd0 + 4 ≤ plan.length ∧
    1 ≤ row1.pd0 ∧ (plan.getD row1.pd0 default).len = 40 ∧
    (∀ i : Fin 4, 1 ≤ i.val → (plan.getD (row1.pd0+i.val) default).len = 32) ∧
    (shape76.levels.getD 1 default).ht = 20 ∧ (shape76.levels.getD 1 default).leafB / 8 = 128 ∧
    (shape76.levels.getD 0 default).draws - 1 = 6 ∧ (shape76.levels.getD 1 default).draws - 1 = 3 ∧
    laneW4 plan openCursor = address 0 ∧ laneW4 plan hiCursor = address 21 ∧
    laneW4 plan oodCursor = address 24 ∧ address 25 = address 24 + 9 * 30 ∧
    laneW4 plan pos0Cursor = address 26 ∧ address 26 = eLane6 plan row0.pd0 + 5 + 4 ∧
    laneW4 plan lamCursor = address 27 ∧ laneW4 plan lastCursor = address 29 ∧
    laneW4 plan scCursor = address 47 ∧ laneW4 plan pos1Cursor = address 49 ∧
    address 49 = eLane6 plan row1.pd0 + 5 + 0 ∧ laneW4 plan sumCursor = address 51
set_option maxHeartbeats 8000000 in
theorem plan_geometry :
    PrefixAligned ∧ SuffixAligned ∧
    (DynamicMatrix.Child.geometry.scalarsAt 2 = geo.scalarsAt 2 ∧
     DynamicMatrix.Child.geometry.laneAt iring = geo.laneAt iring) ∧
    DynamicMatrix.Child.geometry.drawsIn 1 2 = geo.drawsIn 1 2 := by
  decide +kernel
theorem aligned : PrefixAligned := plan_geometry.1
theorem suffix_geometry : SuffixAligned := plan_geometry.2.1
structure Segments (M : Mem) (vs : List V.Val) where
  commit : List V.Val
  tree : List V.Val
  sponge : List V.Val
  link : List V.Val
  typed : List V.Val
  ring : List V.Val
  opening : List V.Val
  eq : vs = (.cap 22 97 :: commit) ++ (tree ++ ((sponge ++ link) ++ (typed ++ (ring ++ opening))))
  cap : Plain M [.D 44,.E 2] (geo.laneAt 1) commit
  treeMatch : Plain M (Lvm6.QK.treeItems 18) (geo.laneAt itree) tree
  spMatch : Plain M (spItemsD8 12) (geo.laneAt isp) sponge
  lkMatch : Plain M linkItems (layEnd (spItemsD8 12) (geo.laneAt isp)) link
  tyMatch : Plain M typedItems (geo.laneAt ity) typed
  ringMatch : Plain M [.B,.G 17,.D 32] (geo.laneAt iring) ring
  opens : Events M plan Auth.openings shape76.levels (wsOf M) openCursor 0 shape76.openPart2 opening
private theorem active_split :
    active = .cap4 0 :: ([.D 44,.E 2] ++ (shape76.treePart ++ (spongeSlice ++
        (linkSlice ++ (typedPart2 ++ (shape76.ringPart true ++ shape76.openPart2)))))) := by
  rw [show active = Trial.items shape76 from rfl,Trial.items,aligned.2.2.1,show shape76.commitPart2 = [.cap4 0,.D 44,.E 2] from rfl]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
attribute [local irreducible] shape76 active plan Auth.openings geo spongeSlice linkSlice typedPart2
theorem segments {M : Mem} {vs : List V.Val}
    (ev : Events M plan Auth.openings shape76.levels (wsOf M) ⟨2,1,0,[],0⟩ 0 active vs) :
    Nonempty (Segments M vs) := by
  obtain ⟨ht,hw,_,pt,ft,ps,fs,pl,fl,py,fy,pr,fr,lc,lt,ls,ll,ly,lr,_⟩ := aligned
  rw [active_split,Events] at ev
  obtain ⟨cap,rest,rfl,hcap,e⟩ := ev
  change cap = [.cap (shape76.levels.getD 0 default).ht ((shape76.levels.getD 0 default).leafB / 8)] at hcap
  rw [ht,hw] at hcap
  subst cap
  obtain ⟨vc,_,rfl,hc,e⟩ := consume [.D 44,.E 2] (by decide) e
  obtain ⟨vt,_,rfl,htr,e⟩ := consume shape76.treePart pt e
  obtain ⟨vs,_,rfl,hsp,e⟩ := consume spongeSlice ps e
  obtain ⟨vl,_,rfl,hlk,e⟩ := consume linkSlice pl e
  obtain ⟨vy,_,rfl,hty,e⟩ := consume typedPart2 py e
  obtain ⟨vr,vo,rfl,hr,ho⟩ := consume _ pr e
  change Plain M [.D 44,.E 2] (laneW4 plan capCursor) vc at hc
  change Plain M _ (laneW4 plan treeCursor) _ at htr
  change Plain M _ (laneW4 plan spongeCursor) _ at hsp
  change Plain M _ (laneW4 plan linkCursor) _ at hlk
  change Plain M _ (laneW4 plan typedCursor) _ at hty
  change Plain M _ (laneW4 plan ringCursor) _ at hr
  rw [lc] at hc
  rw [ft,lt] at htr
  rw [fs,ls] at hsp
  rw [fl,ll] at hlk
  rw [fy,ly] at hty
  rw [fr,lr] at hr
  exact ⟨⟨vc,vt,vs,vl,vy,vr,vo,by simp [List.append_assoc],hc,htr,hsp,hlk,hty,hr,ho⟩⟩
end Trial.Entry.Child76.Refine
