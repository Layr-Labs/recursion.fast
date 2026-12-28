import TerminalInputs
import SparsePack010
import SparsePack013

section ScopeTerminalReduce
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open private Lvm6.Inner4Ary.Node.typedItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.linkItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.Link2Rep from InnerNodeCircuit
open Cost (geo itree isp ity)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000

abbrev linkItems := Lvm6.Inner4Ary.Node.linkItems2 12
abbrev typedItems := Lvm6.Inner4Ary.Node.typedItems2
abbrev linkRep := Lvm6.Inner4Ary.Node.Link2Rep

def tyRuns (M : Mem) (x : Hdr4) (a : Nat) (o : TyOut2C) : Prop :=
  Runs M (layItems typedItems a)
    (ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay true
      (virtFn4At layLeaf4 layPure4 true x) x.accIn.1 x.accIn.2)
    (fun out => o.rx.map (ev2 M) = out.rx ∧ o.ry.map (ev2 M) = out.ry ∧
      o.vPure.map (ev2 M) = out.vPure ∧ o.vLeaf.map (ev2 M) = out.vLeaf ∧
      o.rv.map (ev2 M) = out.rv)

variable {ctx : Ctx} {M : Mem} {q : Stack} {x : Lvm6.Hdr} {h : Hdr4}

attribute [local irreducible] layLeaf4 layPure4 geo typedAt treeG6 spG6MultiD8 ksLinkG6_2

theorem typed_runs (c : Cells M q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (hdr : Inputs M h) (a : Nat) :
    HsA ctx M (typed a gateC) (tyRuns M h a) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [c.flag]; rfl
  rw [typed_eq]
  refine hsA_mono (typedAt_sound layLeaf4 layPure4 h accIn accValue ownC44 ownYC44
    (by decide) (by decide) a gateC gate hdr.right hdr.left hdr.key (acc_words hdr.point hdr.value))
    fun o ht => ?_
  have phi : phiBothE (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay
      (ownC44.map (ev2 M)) = ev2 M ownYC44 := by
    rw [own_point c n,own_value c]
    exact ok
  have ht := ht phi
  rw [hdr.point,hdr.value] at ht
  exact ht

structure Reduced (M : Mem) (h : Hdr4) (t : TreeOutC) (o : PureOutE) : Prop where
  tree : Runs M (layItems (Lvm6.QK.treeItems 18) (geo.laneAt itree)) (Lvm6.K.treeProg 18) (TreeRep M t)
  mode : ev2 M o.isB2 = 1
  sponge : Runs M (layItems (spItemsD8 12) (geo.laneAt isp)) (spCaller6D8 12) (Lvm6.QK.SpRep M o.sp)
  link : Runs M (layItems linkItems (layEnd (spItemsD8 12) (geo.laneAt isp)))
    (ksLinkProg2 true) (linkRep M o.link)
  typed : tyRuns M h (geo.laneAt ity) o.ty

theorem reduced (c : Cells M q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (hdr : Inputs M h) :
    HsA ctx M reduce (fun p => Reduced M h p.1 p.2) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [c.flag]; rfl
  unfold reduce
  refine hsA_bind (Lvm6.QK.treeHar 18 (by decide) (geo.laneAt itree) gateC ctx M gate) fun t ht => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun b hb => ?_
  have eb : ev2 M b = 1 := by simp [ev2,hb]
  refine hsA_bind (spG6MultiD8_har 12 (geo.laneAt isp) gateC gate) fun sp hs => ?_
  refine hsA_bind (ksLinkG6_2_har true (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC gate eb)
    fun l hl => ?_
  refine hsA_bind (typed_runs c n ok hdr (geo.laneAt ity)) fun ty hy => ?_
  exact hsA_pure ⟨ht,eb,hs,hl,hy⟩

end Packed674.Unified.Terminal
end ScopeTerminalReduce

section ScopeTerminalSlices
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open private Lvm6.Inner4Ary.Node.afterV_commit from InnerNodeOpening

structure Plain (M : Mem) (ls : List Lvm6.Item) (a : Nat) (vs : List V.Val) : Prop where
  events : EvMatch M (layItems ls a) (vs.map toEv)
  scalar : NoRows vs
  pow : PowLay M (layItems ls a)

/-- Consume a contiguous arithmetic slice while keeping the open index fixed. -/
theorem consume {M : Mem} {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word}
    {w : WS4Sim} {j : Nat} {R : List Item4} {vs : List V.Val}
    (items : List Item4) (plain : items.all isPlain4 = true)
    (ev : Events M P os L ws w j (items ++ R) vs) :
    ∃ a b, vs = a ++ b ∧ Plain M (items.filterMap toItem6) (laneW4 P w) a ∧
      Events M P os L ws (walkPlan4Sim L w items).2 j R b := by
  induction items generalizing w vs with
  | nil =>
    exact ⟨[], vs, rfl, ⟨List.Forall₂.nil, by simp [NoRows], by simp [PowLay,layItems]⟩, ev⟩
  | cons it items ih =>
    rw [List.all_cons,Bool.and_eq_true] at plain
    obtain ⟨hp,hr⟩ := plain
    rw [List.cons_append,Events] at ev
    obtain ⟨s,t,rfl,head,tail⟩ := ev
    have idx : (stepMeta4 0 j none it).2.1 = j := by cases it <;> simp [isPlain4,stepMeta4] at hp ⊢
    rw [idx] at tail
    obtain ⟨a,b,rfl,hp2,ev2⟩ := ih hr tail
    obtain ⟨x,hx⟩ := toItem6_of_plain hp
    have h1 : EvMatch M (layItems [x] (laneW4 P w)) (s.map toEv) ∧ NoRows s ∧
        PowLay M (layItems [x] (laneW4 P w)) ∧ layEnd [x] (laneW4 P w) = laneW4 P (stepPlan4 L w it).2 := by
      cases it <;> simp only [isPlain4,toItem6,Option.some.injEq,Bool.false_eq_true] at hp hx
      all_goals subst hx; exact head
    have hls : (it::items).filterMap toItem6 = [x] ++ items.filterMap toItem6 := by
      simp [hx]
    refine ⟨s ++ a,b,(List.append_assoc _ _ _).symm,?_,?_⟩
    · rw [hls]
      constructor
      · rw [layItems_append,h1.2.2.2,List.map_append]
        exact List.rel_append h1.1 hp2.events
      · intro v hv
        exact (List.mem_append.mp hv).elim (h1.2.1 v) (hp2.scalar v)
      · rw [layItems_append,h1.2.2.2]
        intro a g hm
        exact (List.mem_append.mp hm).elim (h1.2.2.1 a g) (hp2.pow a g)
    · rw [walkPlan4Sim]; exact ev2

theorem commit_after {M : Mem} (wd a : ℕ) {vc1 : List V.Val}
    (hp : PowLay M (layItems [.D 44, .E 2] a)) (hn : NoRows vc1)
    (he : EvMatch M (layItems [.D 44, .E 2] a) (vc1.map toEv)) :
    afterV (Unified.commit4 wd) (.cap 22 wd :: vc1) =
      some (.ret [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
                  (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]) := by
  have hlay : layItems [.D 44, .E 2] a =
      layItems [.D 44] a ++ (layItems [.E 1] (a + 9 * 44) ++ (layItems [.E 1] (a + 9 * 44 + 2) ++ [])) := by
    simp only [layItems, List.append_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_singleton, List.cons_append]
    rfl
  have hR : Runs M (layItems [.D 44, .E 2] a)
      (draws4E2 43 >>= fun zv => e2Read >>= fun y1 => e2Read >>= fun y2 =>
        pure [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)])
      (· = [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
            (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]) := by
    rw [hlay]
    refine runs_bind (runs_draws4E2 M 43 a) fun zv hzv =>
      runs_bind (runs_e2Read' M (a + 9 * 44)) fun y1 hy1 =>
        runs_bind (runs_e2Read' M (a + 9 * 44 + 2)) fun y2 hy2 =>
          runs_pure (by rw [hzv, hy1, hy2])
  obtain ⟨out, hout, hEq⟩ := afterV_of_runs hR hp hn he
  subst hEq
  have hcap : afterV (VerifierProgram.readCommitment 22 wd) [.cap 22 wd] = some (.ret ()) :=
    Lvm6.Inner4Ary.Node.afterV_commit 22 wd
  unfold Unified.commit4
  rw [show V.Val.cap 22 wd :: vc1 = [.cap 22 wd] ++ vc1 from rfl, afterV_bind_append _ hcap vc1]
  exact hout

def spongeSlice : List Item4 :=
  rep4 12 [.G 1] ++ [.E 25] ++ [.G 4, .D 6, .E 1] ++
  rep4 8 (rep4 14 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 7 (rnd4 2 2) ++ [.E 1] ++ rep4 7 (rnd4 2 2) ++ [.E 64]

def linkSlice : List Item4 :=
  rep4 17 [.G 1] ++ rep4 12 (rnd4 2 2) ++ [.E 6]

open Cost (geo itree isp ity iring iopen)
def capCursor := (stepPlan4 shape.levels ⟨2,1,0,[],0⟩ (.cap4 0)).2
def treeCursor := (walkPlan4Sim shape.levels capCursor [.D 44,.E 2]).2
def spongeCursor := (walkPlan4Sim shape.levels treeCursor shape.treePart).2
def linkCursor := (walkPlan4Sim shape.levels spongeCursor spongeSlice).2
def typedCursor := (walkPlan4Sim shape.levels linkCursor linkSlice).2
def ringCursor := (walkPlan4Sim shape.levels typedCursor typedPart2).2
def openCursor := (walkPlan4Sim shape.levels ringCursor (shape.ringPart true)).2

set_option maxHeartbeats 2600000 in
theorem aligned :
    (shape.levels.getD 0 default).ht = 22 ∧ (shape.levels.getD 0 default).leafB / 8 = 194 ∧
    spongePartD8 12 = spongeSlice ++ linkSlice ∧
    shape.treePart.all isPlain4 = true ∧ shape.treePart.filterMap toItem6 = Lvm6.QK.treeItems 18 ∧
    spongeSlice.all isPlain4 = true ∧ spongeSlice.filterMap toItem6 = spItemsD8 12 ∧
    linkSlice.all isPlain4 = true ∧ linkSlice.filterMap toItem6 = linkItems ∧
    typedPart2.all isPlain4 = true ∧ typedPart2.filterMap toItem6 = typedItems ∧
    (shape.ringPart true).all isPlain4 = true ∧
    (shape.ringPart true).filterMap toItem6 = [.B,.G 17,.D 32] ∧
    laneW4 plan capCursor = geo.laneAt 1 ∧ laneW4 plan treeCursor = geo.laneAt itree ∧
    laneW4 plan spongeCursor = geo.laneAt isp ∧
    laneW4 plan linkCursor = layEnd (spItemsD8 12) (geo.laneAt isp) ∧
    laneW4 plan typedCursor = geo.laneAt ity ∧ laneW4 plan ringCursor = geo.laneAt iring ∧
    laneW4 plan openCursor = geo.laneAt iopen := by
  decide +kernel

structure Segments (M : Mem) (vs : List V.Val) where
  commit : List V.Val
  tree : List V.Val
  sponge : List V.Val
  link : List V.Val
  typed : List V.Val
  ring : List V.Val
  opening : List V.Val
  eq : vs = (.cap 22 194 :: commit) ++ (tree ++ ((sponge ++ link) ++ (typed ++ (ring ++ opening))))
  cap : Plain M [.D 44,.E 2] (geo.laneAt 1) commit
  treeMatch : Plain M (Lvm6.QK.treeItems 18) (geo.laneAt itree) tree
  spMatch : Plain M (spItemsD8 12) (geo.laneAt isp) sponge
  lkMatch : Plain M linkItems (layEnd (spItemsD8 12) (geo.laneAt isp)) link
  tyMatch : Plain M typedItems (geo.laneAt ity) typed
  ringMatch : Plain M [.B,.G 17,.D 32] (geo.laneAt iring) ring
  opens : Events M plan openings shape.levels (wsOf M) openCursor 0 shape.openPart2 opening

private theorem schedule_split :
    schedule = .cap4 0 :: ([.D 44,.E 2] ++ (shape.treePart ++ (spongeSlice ++
        (linkSlice ++ (typedPart2 ++ (shape.ringPart true ++ shape.openPart2)))))) := by
  rw [schedule,aligned.2.2.1,show shape.commitPart2 = [.cap4 0,.D 44,.E 2] from rfl]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

attribute [local irreducible] shape schedule plan openings geo spongeSlice linkSlice typedPart2

theorem segments {M : Mem} {vs : List V.Val}
    (ev : Events M plan openings shape.levels (wsOf M) ⟨2,1,0,[],0⟩ 0 schedule vs) :
    Nonempty (Segments M vs) := by
  obtain ⟨ht,hw,_,pt,ft,ps,fs,pl,fl,py,fy,pr,fr,lc,lt,ls,ll,ly,lr,_⟩ := aligned
  rw [schedule_split,Events] at ev
  obtain ⟨cap,rest,rfl,hcap,e⟩ := ev
  change cap = [.cap (shape.levels.getD 0 default).ht ((shape.levels.getD 0 default).leafB / 8)] at hcap
  rw [ht,hw] at hcap
  subst cap
  obtain ⟨vc,_,rfl,hc,e⟩ := consume [.D 44,.E 2] (by decide) e
  obtain ⟨vt,_,rfl,htr,e⟩ := consume shape.treePart pt e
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

end Packed674.Unified.Terminal
end ScopeTerminalSlices

section ScopeTerminalPhases
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open private Lvm6.Inner4Ary.Node.afterV_treeProg18_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens from Lvm6Inner4Node

structure Results where
  tree : Lvm6.K.TreeOut
  sponge : Lvm6.K.SpOut
  link : Link2Out
  typed : Ty2Out

structure Matches (M : Mem) (t : TreeOutC) (o : PureOutE) (r : Results) : Prop where
  tree : TreeRep M t r.tree
  treeShape : r.tree.ρ.length = 17 ∧ r.tree.en.pt.length = 22 ∧ r.tree.en.s.length = 64
  sponge : Lvm6.QK.SpRep M o.sp r.sponge
  spongeShape : SpongeShapeD8 12 r.sponge
  link : linkRep M o.link r.link
  linkShape : r.link.kchal.length = 17 ∧ r.link.shift.length = 12 ∧ r.link.vals.length = 6
  typed : o.ty.rx.map (ev2 M) = r.typed.rx ∧ o.ty.ry.map (ev2 M) = r.typed.ry ∧
    o.ty.vPure.map (ev2 M) = r.typed.vPure ∧ o.ty.vLeaf.map (ev2 M) = r.typed.vLeaf ∧
    o.ty.rv.map (ev2 M) = r.typed.rv
  typedShape : r.typed.ry.length = 22 ∧ r.typed.rv.length = 4

def commitClaims (M : Mem) : List StackClaim6 :=
  let a := geo.laneAt 1
  [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
   (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]

def Results.high (r : Results) (y : Hdr4) : Reduction :=
  (⟨r.tree.en.pt.take 21, fun z => r.tree.en.s.getD z 0⟩, treeCols4 y.h r.tree)

def Results.low (r : Results) : Reduction :=
  (⟨r.sponge.2.2.2.pt ++ [0,0], fun z => r.sponge.2.2.2.s.getD z 0⟩, spClaims4 r.sponge r.link)

def Results.stackClaims (r : Results) (M : Mem) (y : Hdr4) :=
  claims (commitClaims M) (r.high y) r.low (ty2Claims4At layLeaf4 layPure4 true r.typed)

noncomputable def Results.tail (r : Results) (M : Mem) (y : Hdr4) :=
  finish (slices (r.high y) r.low) (r.stackClaims M y)

attribute [local irreducible] layLeaf4 layPure4 geo shape schedule plan openings finish

theorem phases {M : Mem} {h : Header} {t : TreeOutC} {o : PureOutE}
    {vs : List V.Val} (seg : Segments M vs) (red : Reduced M (nodeHeader h) t o) :
    ∃ r : Results, Matches M t o r ∧
      (afterV (r.tail M (treeHeader h)) (seg.ring ++ seg.opening) = some (.ret true) →
        V.replay (Unified.program (nodeHeader h) (treeHeader h)) vs = true) := by
  have hc := commit_after 194 _ seg.cap.pow seg.cap.scalar seg.cap.events
  obtain ⟨tr,ht,rt⟩ := afterV_of_runs red.tree seg.treeMatch.pow seg.treeMatch.scalar seg.treeMatch.events
  obtain ⟨sp,hs,rs⟩ := afterV_of_runs red.sponge seg.spMatch.pow seg.spMatch.scalar seg.spMatch.events
  obtain ⟨lk,hl,rl⟩ := afterV_of_runs red.link seg.lkMatch.pow seg.lkMatch.scalar seg.lkMatch.events
  obtain ⟨ty,hy,ry⟩ := afterV_of_runs red.typed seg.tyMatch.pow seg.tyMatch.scalar seg.tyMatch.events
  let r : Results := ⟨tr,sp,lk,ty⟩
  refine ⟨r,⟨rt,Lvm6.Inner4Ary.Node.afterV_treeProg18_lens _ _ ht,
    rs,Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens _ _ hs,
    rl,Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens true _ _ hl,
    ry,Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens _ _ _ _ _ _ _ _ _ _ hy⟩,?_⟩
  intro hend
  have tv : afterV (tree4Leaf (treeHeader h)) seg.tree = some (.ret (r.high (treeHeader h))) := by
    unfold tree4Leaf
    rw [← List.append_nil seg.tree,afterV_bind_append _ ht]; rfl
  have sv : afterV (sponge4Pure true (nodeHeader h)) (seg.sponge ++ seg.link) =
      some (.ret r.low) := by
    unfold sponge4Pure spongePhaseInner4
    rw [← List.append_nil seg.link,bind_assoc,afterV_bind_append _ hs,bind_assoc,afterV_bind_append _ hl]
    rfl
  have yv : afterV (typed4Pure true (nodeHeader h)) seg.typed =
      some (.ret (ty2Claims4At layLeaf4 layPure4 true ty)) := by
    have len : (nodeHeader h).accIn.1.length = phiVarsBoth := by simp [nodeHeader,phiVarsBoth]
    have req : afterV (VerifierProgram.require ((nodeHeader h).accIn.1.length = phiVarsBoth)) [] =
        some (.ret ()) := by unfold VerifierProgram.require; rw [ite_eq_left len]; rfl
    unfold typed4Pure typed4PureAt
    rw [show seg.typed = [] ++ (seg.typed ++ []) by simp,afterV_bind_append _ req,afterV_bind_append _ hy]
    rfl
  apply Lvm6.Node.replay_of_afterV
  rw [seg.eq,Unified.program,afterV_bind_append _ hc,Unified.reductions,afterV_bind_append _ tv,
    afterV_bind_append _ sv,afterV_bind_append _ yv]
  exact hend

attribute [local irreducible] reduce circuit Cost.opening Emit.packet program

/-- All arithmetic preceding the two-slice batch follows from the actual
    circuit and the public matrix check. The continuation consumes only
    the batch and opening constraints and the corresponding event suffix. -/
theorem arithmetic_of_tail {ly : Lay} {z : Nat → FK} {q : Stack} {x : Lvm6.Hdr}
    (c : Cells (memOf ly z) q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (sat : Satisfied ly z)
    (tail : let M := memOf ly z
            let h := localHeader M (Emit.packet q).π
            ∀ {vs} (seg : Segments M vs) {t o p} {r : Results},
            Ok (ctxOf program) M (Cost.opening t o layLeaf4 layPure4 ccbC gateC) p →
            ev2 M o.isB2 = 1 → Matches M t o r →
            afterV (r.tail M (treeHeader h)) (seg.ring ++ seg.opening) = some (.ret true)) :
    Arithmetic (memOf ly z) (localHeader (memOf ly z) (Emit.packet q).π) := by
  intro vs events
  obtain ⟨seg⟩ := segments events
  obtain ⟨hr,_,_,p,hp⟩ := circuit_parts sat.main
  have red := reduced c n ok (inputs c) _ hr.1 hr.2
  obtain ⟨r,rep,run⟩ := phases seg red
  exact run (tail seg hp red.mode rep)

end Packed674.Unified.Terminal
end ScopeTerminalPhases

section ScopeTerminalBatch
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open Lvm6.Inner4Ary.Out
open Lvm.X (digW wsAt)
open private Packed674.Unified.Terminal.digest from TerminalParse
open private Lvm6.Inner4Ary.Node.afterV_of_runsO_bl from InnerNodeOpening

variable {M : Mem} {q : Stack} {pub : Nat → K}
  {t : TreeOutC} {o : PureOutE} {r : Results}

theorem scalar_lanes : geo.scalarsAt 2 =
    [ld2 (geo.laneAt 1 + 9 * 44),ld2 (geo.laneAt 1 + 9 * 44 + 2)] := by
  rfl

attribute [local irreducible] Emit.packet Emit.plan Emit.openings geo layLeaf4 layPure4
  shape schedule digAt readDigestAt

def headerTree (M : Mem) (q : Stack) :=
  treeHeader (localHeader M (Emit.packet q).π)

theorem high_word (c : Cells M q pub) {i : Nat} (hi : i < 4) :
    K.ofLane (dLane (headerTree M q).h i) = kv M (hdrLaneC (21+i)) := by
  have hd : (headerTree M q).h = digAt M.k (11+21) :=
    Packed674.Unified.Terminal.digest c 21 (by decide)
  have h : digAt M.k (11+21) = digW (wsAt (Emit.lane q) (11+21) 4) :=
    digAt_eq_digW4 fun j hj => by
      simpa only [sbC,zero_add] using c.lane_eq (11+21+j) (by omega)
  rw [hd,h,Lvm6.X.dLane_digW (Lvm.X.length_wsAt _ _ _) hi]
  simp only [wsAt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,Lvm6.X.u64]
  rw [← c.lane_eq _ (by omega),← Nat.add_assoc]
  simp only [sbC,zero_add,kv,hdrLaneC,← Nat.add_assoc]
  rfl

def ringValues (t : TreeOutC) (o : PureOutE) (z : C2) (tv : List C2) : List C2 :=
  geo.scalarsAt 2 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]

theorem slice_values (rep : Matches M t o r) (y : Hdr4) :
    (slices (r.high y) r.low).map (fun c ↦ List.ofFn c.s) =
      [t.s.map (ev2 M),o.sp.s.map (ev2 M)] := by
  have ht := rep.treeShape.2.2
  have hs := rep.spongeShape.2.2.2.2.2.2.2
  rw [rep.tree.2.2.2.2.2,rep.sponge.2.2.2.2.2]
  simp only [slices,extendSlice,Results.high,Results.low,List.map_cons,List.map_nil,
    List.cons.injEq,and_true]
  constructor
  · refine List.ext_getElem (by rw [List.length_ofFn,ht]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ 0 (by rw [ht]; exact hi)
  · refine List.ext_getElem (by rw [List.length_ofFn,hs]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ 0 (by rw [hs]; exact hi)

theorem stack_values (c : Cells M q pub) (rep : Matches M t o r)
    {z : C2} {tv : List C2} (hz2 : ev2 M z = 0)
    (hprTv : tv.map (ev2 M) = (List.range 4).map fun m =>
      (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re))) :
    (r.stackClaims M (headerTree M q)).map (·.2) = (ringValues t o z tv).map (ev2 M) := by
    obtain ⟨hδ,hρ,hdd,_,_,_⟩ := rep.tree
    obtain ⟨_,hSpV,_,hSpCout,_,_⟩ := rep.sponge
    have hSpShape := rep.spongeShape
    have hLkVals := rep.link.2.2.2
    have hvsLen := rep.linkShape.2.2
    have hTyRv := rep.typed.2.2.2.2
    have hzk : kv M z.re = 0 := kv_re_zero hz2
    have hC1 : (commitClaims M).map (·.2) = (geo.scalarsAt 2).map (ev2 M) := by
      rw [scalar_lanes]; rfl
    have hC2 : ((List.range 4).map fun m => r.tree.dd.getD m 0 + eqAtF r.tree.ρ 0 * kF (r.tree.δ.getD m 0)) =
        tv.map (ev2 M) := by
      rw [hprTv]
      apply List.map_congr_left; intro m _
      have hδM : r.tree.δ.getD m 0 = kv M (t.δ.getD m z.re) := by
        rw [← hδ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases t.δ[m]? <;> simp [hzk]
      rw [← hdd, hδM, ← hρ]
    have hC3 : ((List.range 4).map fun m => r.tree.dd.getD (4 + m) 0) =
        ((List.range 4).map fun m => t.dd.getD (4 + m) z).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m _
      simp only [Function.comp_def, ← hdd, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases t.dd[4 + m]? <;> simp [hz2]
    have hC4 : ((List.range 4).map fun m => kF (K.ofLane (dLane (headerTree M q).h m))) =
        ((List.range 4).map fun m => (⟨hdrLaneC (21 + m), z.re⟩ : C2)).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m hm
      have hm4 := List.mem_range.mp hm
      simp only [Function.comp_def, ev2_mk]
      rw [high_word c hm4, hzk]; rfl
    have hTC : (treeCols4 (headerTree M q).h r.tree).map (·.2) =
        ((List.range 4).map fun m => r.tree.dd.getD m 0 + eqAtF r.tree.ρ 0 * kF (r.tree.δ.getD m 0)) ++
        ((List.range 4).map fun m => r.tree.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m => kF (K.ofLane (dLane (headerTree M q).h m))) := by
      simp only [treeCols4, List.map_append, List.map_map, Function.comp_def]
    have hSpVMap : ((List.range 25).map fun l => r.sponge.2.1.getD l 0) = o.sp.v.map (ev2 M) := by
      rw [hSpV]
      refine List.ext_getElem (by simp [hSpShape.2.1]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem r.sponge.2.1 0 (by rw [hSpShape.2.1]; simpa using hi)
    have hLkVMap : [r.link.vals.getD 0 0, r.link.vals.getD 1 0, r.link.vals.getD 2 0,
        r.link.vals.getD 3 0, r.link.vals.getD 4 0, r.link.vals.getD 5 0] = o.link.vals.map (ev2 M) := by
      rw [hLkVals]
      match hvs : r.link.vals, hvsLen with
      | [a0, a1, a2, a3, a4, a5], _ => rfl
    have hTyVMap : [r.typed.rv.getD 1 0, r.typed.rv.getD 2 0, r.typed.rv.getD 0 0, r.typed.rv.getD 3 0] =
        [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z].map (ev2 M) := by
      simp only [List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hz2, hTyRv]
    have hSpClV : (spClaims4 r.sponge r.link).map (·.2) =
        [r.sponge.2.2.1.cout] ++ ((List.range 25).map fun l => r.sponge.2.1.getD l 0) ++
        [r.link.vals.getD 0 0, r.link.vals.getD 1 0, r.link.vals.getD 2 0,
         r.link.vals.getD 3 0, r.link.vals.getD 4 0, r.link.vals.getD 5 0] := by
      simp only [spClaims4, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    have hTyClV : (ty2Claims4At layLeaf4 layPure4 true r.typed).map (·.2) =
        [r.typed.rv.getD 1 0, r.typed.rv.getD 2 0, r.typed.rv.getD 0 0, r.typed.rv.getD 3 0] := by
      simp only [ty2Claims4At, reg2Claim4, List.map_cons, List.map_nil]
    have lift (b : Bool) (cs : List StackClaim6) :
        (cs.map (extendClaim 21 b)).map (·.2) = cs.map (·.2) := by rw [List.map_map]; rfl
    simp only [Results.stackClaims,claims,Results.high,Results.low,ringValues,List.map_append,
      lift,hC1,hTC,hC2,hC3,hC4,hSpClV,hTyClV,← hSpCout,hSpVMap,hLkVMap,hTyVMap,
      List.map_cons,List.map_nil,List.append_assoc]

/-- Only the four substituted fields are read by ringPhase6. -/
def batchShape : Lvm6.Shape :=
  { P17B with M := 22, gRing := 17, J₀ := 52, L₀ := Unified.L0_4 }

theorem ring_shape (rep : Matches M t o r) (y : Hdr4) :
    ringOK batchShape (slices (r.high y) r.low) := by
  refine ⟨by decide,by decide,?_,rfl⟩
  have ht := rep.treeShape.2.1
  have hs := rep.spongeShape.2.2.2.2.2.2.1
  simp [slices,Results.high,Results.low,extendSlice,ht,hs,batchShape]

theorem stack_size (r : Results) (M : Mem) (y : Hdr4) :
    (r.stackClaims M y).length = 50 := by
  simp [Results.stackClaims,Results.high,Results.low,claims,treeCols4,spClaims4,
    ty2Claims4At,commitClaims]

theorem batch_after {ctx : Ctx} {p : Ptr} {vs : List V.Val} {gate : Cell}
    (c : Cells M q pub) (rep : Matches M t o r) (g : gate.val M = 1)
    {z : C2} {tv : List C2} (hz2 : ev2 M z = 0)
    (hprTv : tv.map (ev2 M) = (List.range 4).map fun m =>
      (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re)))
    (ring : Plain M [.B,.G 17,.D 32] (geo.laneAt iring) vs)
    (ok : Ok ctx M (ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gate) p) :
    let sl := slices (r.high (headerTree M q)) r.low
    let st := r.stackClaims M (headerTree M q)
    let rp := (ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gate p).1
    ∃ cl, afterV (Unified.batch 17 sl st) vs = some (.ret cl) ∧ RingPhRep sl st M rp cl := by
  let sl := slices (r.high (headerTree M q)) r.low
  let st := r.stackClaims M (headerTree M q)
  have size : st.length + 2 ≤ batchShape.J₀ := by unfold st; rw [stack_size]; decide
  have rs := ring_shape rep (headerTree M q)
  have har := ringPhaseHar batchShape sl st rs size t.s o.sp.s (ringValues t o z tv)
    (geo.laneAt iring) gate ctx M g p ok.1 ok.2
  have eq : ringPhase6 batchShape sl st = Unified.batch 17 sl st := by
    unfold ringPhase6 VerifierProgram.require
    rw [ite_eq_left rs]
    rfl
  rw [eq] at har
  obtain ⟨cl,hv,hr⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl (lay := layItems [.B,.G 17,.D 32] (geo.laneAt iring)) (M := M) (p := Unified.batch 17 sl st) har ring.pow ring.scalar ring.events
  exact ⟨cl,hv,hr (slice_values rep _) (stack_values c rep hz2 hprTv)⟩

attribute [local irreducible] Cost.afterBatch ringPhaseGen Lvm6.Leaf.Dep.ccPreL Unified.opening

/-- The suffix consumes the exact ring claim obtained above and its one
    opening. It has no access to the commitments or reduction event lists. -/
def OpeningReplay (M : Mem) (q : Stack) (ctx : Ctx) : Prop :=
  ∀ {vs} (seg : Segments M vs) {t o p} {r : Results} {z one rp cl},
    Ok ctx M (Cost.afterBatch t o layLeaf4 layPure4 ccbC gateC z one rp) p →
    ev2 M z = 0 → ev2 M one = 1 → ev2 M o.isB2 = 1 → Matches M t o r →
    RingPhRep (slices (r.high (headerTree M q)) r.low) (r.stackClaims M (headerTree M q)) M rp cl →
    afterV (Unified.opening cl) seg.opening = some (.ret true)

theorem arithmetic_of_opening {ly : Lay} {z : Nat → FK} {x : Lvm6.Hdr}
    (c : Cells (memOf ly z) q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (sat : Satisfied ly z)
    (tail : OpeningReplay (memOf ly z) q (ctxOf program)) :
    Arithmetic (memOf ly z) (localHeader (memOf ly z) (Emit.packet q).π) := by
  apply arithmetic_of_tail c n ok sat
  intro M h vs seg t o p r op mode rep
  have g : gateC.val M = 1 := by
    change FE.ofK ((memOf ly z).k (pbC+1)) = 1
    rw [c.flag]; rfl
  unfold Cost.opening at op
  obtain ⟨pre,rest,_⟩ := Lvm.QSig.ok_bind' op
  obtain ⟨ring,hop,_⟩ := Lvm.QSig.ok_bind' rest
  obtain ⟨hz,hone,htv⟩ := hsA_of_hs (hs_ccPreL t) p pre.1 pre.2
  have hz2 := Lvm6.QC.ev2_of_zero hz
  obtain ⟨cl,hv,hr⟩ := batch_after c rep g hz2 htv seg.ringMatch ring
  unfold Results.tail finish
  refine (afterV_bind_append Unified.opening hv seg.opening).trans ?_
  exact tail seg hop hz2 hone mode rep hr

end Packed674.Unified.Terminal
end ScopeTerminalBatch

section ScopeTerminalFold
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (valAtJoint valsGenJoint)
open private Lvm6.Inner4Ary.foldN_split_top from Lvm6Inner4Q
open private Lvm6.Inner4Ary.foldN_shift_base from Lvm6Inner4Q
open private Lvm6.Inner4Ary.Node.ev2_laneCN from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.vals4KStd_eq_foldN from InnerNodeOpening

private theorem prefix_fold (x : E2) (j : ℕ) (rs : List (Lvm6.Whir.Rnd E2)) (f g : ℕ → E2)
    (eq : ∀ i < 2 ^ j, f i = g i) : foldN x j rs f 0 = foldN x j rs g 0 := by
  induction j generalizing rs f g with
  | zero => exact eq 0 (by decide)
  | succ j ih =>
    rw [foldN,foldN]
    apply ih
    intro i hi
    rw [pow_succ] at eq
    rw [eq _ (by omega),eq _ (by omega)]

/-- The extra high variable is the eighth fold. The reversed row
    contains 96 tree limbs followed by 98 node limbs. -/
theorem joint_fold (x : E2) (rs : List (Lvm6.Whir.Rnd E2)) (row : List K) :
    foldN x 8 rs (Unified.lane row) 0 =
      (((rs.drop 7).headD default).β * x + ((rs.drop 7).headD default).α) *
        foldN x 7 rs (lane4KContig 98 (row.drop 96)) 0 +
      foldN x 7 rs (lane4KTree96 (row.take 96)) 0 := by
  have lo : foldN x 7 rs (Unified.lane row) 0 =
      foldN x 7 rs (lane4KContig 98 (row.drop 96)) 0 := by
    apply prefix_fold
    intro i hi
    exact ite_eq_left hi
  have hi : foldN x 7 rs (Unified.lane row) (1+0) =
      foldN x 7 rs (lane4KTree96 (row.take 96)) 0 := by
    rw [← Lvm6.Inner4Ary.foldN_shift_base x 7 rs (Unified.lane row) 1 0]
    apply prefix_fold
    intro i _
    simp [Unified.lane]
  rw [Lvm6.Inner4Ary.foldN_split_top x 7 rs (Unified.lane row) 0,hi,lo,add_comm]
  rw [add_comm ((rs.drop 7).headD default).α]

private theorem low_lane {M : Mem} {zk : Cell} (hzk : kv M zk = 0)
    (r : List (Option ℕ)) (n : ℕ) (hn : n < 98) :
    ev2 M (laneCN 194 zk r n) = lane4KContig 98 ((r.map (lw M)).drop 96) n := by
  rw [Lvm6.Inner4Ary.Node.ev2_laneCN hzk,lane4KContig,ite_eq_left hn,
    List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_drop,
    show 96 + (98-1-n) = 194-1-n by omega]

private theorem upper_lane {M : Mem} {zk : Cell} (hzk : kv M zk = 0)
    (r : List (Option ℕ)) (n : ℕ) :
    ev2 M (laneCN 96 zk r n) = algebraMap K E2 (((r.map (lw M)).take 96).getD (95 - n) 0) := by
  rw [Lvm6.Inner4Ary.Node.ev2_laneCN hzk,List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega)]
theorem hs_valAtJoint {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 8) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtJoint z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 8 rs (Unified.lane (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 8)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 8 - 1) ≤ max (κ + 1) 8 := by omega
  unfold valAtJoint
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 8, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldG98 hz _ rc rs hrep _ (lane4KContig 98 ((r.map (lw M)).drop 96))
      (fun n hn' => by rw [Lvm6.QC.getD_range_map _ _ hn',low_lane hzk _ _ hn'])
      (fun n hn' => by simp [lane4KContig,show ¬ n < 98 by omega])) fun lo hlo =>
    hs_bind (hs_foldGTree96 hz _ rc rs hrep _ (lane4KTree96 ((r.map (lw M)).take 96))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : n < 96), upper_lane hzk]
        simp [lane4KTree96, leaf4LaneIdx, hn'])
      (fun q hq t ht => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : 64 + 8 * q + t < 96), upper_lane hzk]
        have h1 : ¬ (64 + 16 * q + t < 64) := by omega
        have h2 : 64 + 16 * q + t < 128 := by omega
        have hdiv : (64 + 16 * q + t - 64) / 16 = q := by omega
        have hmod : (64 + 16 * q + t - 64) % 16 = t := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hdiv, hmod, ht])
      (fun q hq t ht => by
        have h1 : ¬ (64 + 16 * q + 8 + t < 64) := by omega
        have h2 : 64 + 16 * q + 8 + t < 128 := by omega
        have hmod : ¬ ((64 + 16 * q + 8 + t - 64) % 16 < 8) := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hmod]))
    fun upper hu => hs_bind (hs2_mul _ _ _) fun cc hcc =>
    hs_bind (hs2_mul cc lo upper) fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  obtain ⟨ha,hb,_⟩ := rnds_head hz (rnds_drop hrep 7)
  have hL : ((List.range 8).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 8).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hcc, ha, hb, hlo, hu, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add,joint_fold]

theorem valsGenJoint_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd Unified.lane 22 8 14 (by norm_num) rs) 15
      (valsGenJoint 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 8 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 8 rs (Unified.lane ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtJoint hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 8 rs (Unified.lane ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [Lvm6.Inner4Ary.Node.vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

end Packed674.Unified.Terminal
end ScopeTerminalFold
