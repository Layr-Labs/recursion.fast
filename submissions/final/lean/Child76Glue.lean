import Child76Cols
import Child76Ring
import TerminalSuffix
section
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
def Tail2Public (ps : Array Nat) (M : Mem) {ko t n : ℕ} (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 ko t n) : Prop :=
  oc.hi.map (ev2 M) = o.hi ∧
  oc.z.map (ev2 M) = List.ofFn o.z ∧
  oc.z'.map (ev2 M) = List.ofFn o.z' ∧
  ev2 M oc.y = o.y ∧
  ev2 M oc.y' = o.y' ∧
  ps.toList = List.ofFn (fun k => (o.ps k : ℕ)) ∧
  ev2 M oc.lam = o.lam ∧
  o.cSum = ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 ∧
  oc.c.length = t
theorem claimGluePublic {ps : Array Nat} {c : Ctx} {M : Mem} (σc : C2) (rc : List RndC)
    (rs : List (Lvm6.Whir.Rnd E2)) (oc : TailOut2C)
    {ko t n : ℕ} (o : Lvm6.Whir.TailOut2 E2 ko t n)
    (hr : RndsRep M rc rs) (hoc : Tail2Public ps M oc o) :
    HsA c M (claimGlue2G σc rc oc) fun s =>
      ev2 M s = Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC rs.length rs (ev2 M σc))
        o.y o.y' o.lam o.cSum := by
  obtain ⟨_, _, _, hy, hy', _, hlam, hcsum, hclen⟩ := hoc
  unfold claimGlue2G
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf =>
    hs_bind (hs_g2Zero σc) fun z hz =>
      hs_bind (hs_g2Mul oc.lam oc.y σf) fun acc1 hacc1 =>
        hs_bind (hs_g2Mul oc.lam oc.lam z) fun lam2 hlam2 =>
          hs_bind (hs_g2Mul lam2 oc.y' acc1) fun acc2 hacc2 =>
            hs_mono (hs_psumG hz oc.lam oc.c 1 lam2 acc2 (by
              rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun s hs => ?_)
  have hof : oc.c.map (ev2 M) = List.ofFn fun k : Fin t => (oc.c.map (ev2 M)).getD k 0 := by
    apply List.ext_getElem (by simp [hclen])
    intro k hk _
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ 0 hk).symm
  rw [hs, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero,
    hσf rs hr, hof, psV_ofFn, hy, hy', hlam, hcsum, Lvm6.Whir.gluedCSum]
  have hsum : ∑ k : Fin t, o.lam ^ (1 + (k : ℕ) + 2) * (oc.c.map (ev2 M)).getD k 0 =
      ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]; ring
theorem gluePublic (ps : Array Nat) {ℓ : ℕ} (w : Lvm6.Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop)
    (wGp : List RndC → List C2 → Cell → BM C2)
    (hwok : Lvm6.Whir.wokE 15 ℓ w) (hwp : WAt Pre w wGp)
    (rcP : List RndC) (rs : List (Lvm6.Whir.Rnd E2))
    (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 14 31 (2 ^ 22))
    (wss : List (List C2)) (hlenP : rs.length = ℓ) :
    WAt (ℓ := 6) (fun M => Pre M ∧ RndsRep M rcP rs ∧ Tail2Public ps M oc o)
      (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE ℓ rs w) o)
      (Trial.glue ps wGp rcP oc wss) := by
  intro c M ⟨hP, hrP, hoc⟩ rc rs' hr' hl' τ hτ gate hgate
  obtain ⟨_, hzs, hzs', _, _, hps, hlam, _, _⟩ := hoc
  have hν : oc.z.length = 15 := by simpa using congrArg List.length hzs
  have hν' : oc.z'.length = 15 := by simpa using congrArg List.length hzs'
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = 9 := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
  unfold Trial.glue
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone => ?_
  have hone' : ev2 M one = 1 := ev2_one' hone
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X => 1 + ((oc.z.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc1 hacc1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam oc.lam z)) fun lam2 hlam2 => ?_
  refine hsA_bind (hsA_prodFG hz hone' oc.z'.length (eqFac z one oc.z')
    (fun i X => 1 + ((oc.z'.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z' i x)) _) fun ev' hev' => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul lam2 ev' acc1)) fun acc2 hacc2 => ?_
  refine hsA_mono (publicCols_ok hz hone' oc.lam _ ps lam2 acc2 (by
    rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun r hr => ?_
  have hma : Lvm6.Whir.MA ((rs'.map (·.α)).length + 9)
      (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE ℓ rs w) o).2 := by
    rw [List.length_map, hl']
    exact (hglue_E2Std_2L (by norm_num) w hwok rs o).2
  rw [wFolds_snd 6 rs' _ hl', foldsT_MA _ _ 9 hma, hr, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2,
    Lvm6.QC.ev2_of_zero hz, add_zero, hev, hev', hpv, ← hY]
  rw [hps, colsV_ofFn, hν, hν', ← eqL_eq o.z _ hzs, ← eqL_eq o.z' _ hzs', hlam]
  have hsum : ∑ k : Fin 31, o.lam ^ (1 + (k : ℕ) + 2) *
        Lvm6.Whir.colL 15 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) =
      ∑ k : Fin 31, o.lam ^ ((k : ℕ) + 3) *
        Lvm6.Whir.colL 15 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]
  show _ = _ + o.lam * _ + o.lam ^ 2 * _ + _
  ring
end Trial.Entry.Child76.Refine
end
section
section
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
open Lvm6.Leaf.Dep
open DynamicMatrix.Child (child geometry)
def afterRing (a b : Array Nat) (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC) :=
  Trial.batch Replay.cfg geometry plan DynamicMatrix.Child.openings
    (positions Auth.first a) (positions Auth.second b) t o layLeaf4 layPure4 ccbC gateC z one rp
def throughRing (a b : Array Nat) (t : TreeOutC) (o : PureOutE) : BM Unit := do
  let (z,one,tv) ← ccPreL t
  let rp ← ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gateC
  afterRing a b t o z one rp
theorem prefixGeometry :
    geometry.scalarsAt 2 = geo.scalarsAt 2 ∧ geometry.laneAt iring = geo.laneAt iring := plan_geometry.2.2.1
attribute [local irreducible] geometry geo ringPhaseGen ccPreL Trial.batch
theorem throughRing_eq (a b : Array Nat) (t : TreeOutC) (o : PureOutE) :
    endCode a b t o = throughRing a b t o := by
  simp only [endCode,Trial.finish,throughRing,afterRing,ringValues,prefixGeometry.1,prefixGeometry.2]
def OpeningHigh (M : Mem) (a b : Array Nat) (ctx : Ctx) : Prop :=
  ∀ {vs} (seg : Segments M vs) {t o p} {r : Results} {z one rp cl},
    Ok ctx M (afterRing a b t o z one rp) p →
    ev2 M z = 0 → ev2 M one = 1 → ev2 M o.isB2 = 1 → Matches M t o r →
    RingPhRep (slices (r.high (treeHeader (head76 M))) r.low)
      (r.stackClaims M (treeHeader (head76 M))) M rp cl →
    afterV (openingHigh cl) seg.opening = some (.ret true)
attribute [local irreducible] afterRing openingHigh programHigh reduce Child76.packet
theorem arithmetic_of_opening {ly : Lay} {u : Nat → FK} {a b : Array Nat}
    (flag : (memOf ly u).k (pbC+1) = 1) (phi : Own (memOf ly u))
    (sat : Satisfied76 a b ly u) (gs : guardInner4All = true)
    (tail : OpeningHigh (memOf ly u) a b (ctxOf (child a b))) :
    Arithmetic76 (memOf ly u) (head76 (memOf ly u)) := by
  apply arithmetic gs
  intro vs events
  obtain ⟨seg⟩ := segments events
  obtain ⟨hr,_,_,p,op⟩ := Child76.circuit sat.main
  have red := reduced flag phi (inputs _) _ hr.1 hr.2
  obtain ⟨r,rep,run⟩ := phases (h := head76 (memOf ly u)) seg red
  apply run
  have g : gateC.val (memOf ly u) = 1 := by
    change FE.ofK ((memOf ly u).k (pbC+1)) = 1
    rw [flag]; rfl
  rw [throughRing_eq] at op
  unfold throughRing at op
  obtain ⟨pre,rest,_⟩ := Lvm.QSig.ok_bind' op
  obtain ⟨ring,hop,_⟩ := Lvm.QSig.ok_bind' rest
  obtain ⟨hz,hone,htv⟩ := hsA_of_hs (hs_ccPreL _) p pre.1 pre.2
  have hz2 := Lvm6.QC.ev2_of_zero hz
  obtain ⟨cl,hv,hring⟩ := batch_after rep g hz2 htv seg.ringMatch ring
  unfold tailHigh finishHigh
  refine (afterV_bind_append openingHigh hv seg.opening).trans ?_
  exact tail seg hop hz2 hone red.mode rep hring
end Trial.Entry.Child76.Refine
end
section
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
open Lvm6.Leaf.Dep
def openingProgram (pa pb : Array Nat) (gate : Cell) (σc : C2)
    (w0 : List RndC → List C2 → Cell → BM C2)
    (a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (e0 e1 : ℕ) : BM Unit := do
  let (r0,c0,p0) ← levelGenW4_2 (kq := 6) 7 14 o0.t (fun _ _ => pure [])
    (Trial.publicVals pa) a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 e0 97 gate
  let s1 ← claimGlue2G σc r0 c0
  let w1 := Trial.glue pa w0 r0 c0 p0
  let _ ← finGen4 (kq := 3) 518 9 6 (fun _ _ => pure [])
    (fun rc _ rows g => finalFold pb rc rows g)
    (fun _ _ _ => pure ((List.range pb.size).map fun i => ld2 (pbC+400+2*i))) w1
    a1Rnd a1Sc a1Pos a1Sum o1 e1 128 s1 gate
  pure ()
def suffixProgram (pa pb : Array Nat) (σc : C2) (w0 : List RndC → List C2 → Cell → BM C2) :=
  openingProgram pa pb gateC σc w0 (address 0) (address 21) (address 24) (address 25)
    (address 26) (address 27) (address 29) (address 47) (address 49) (address 51)
    row0 row1 (eLane6 plan row0.i0) (eLane6 plan row1.i0)
variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results} {rp : RingPhC}
  {ctx : Ctx} {z one : C2} {cl : StackClaim6}
theorem weight_ok (y : Hdr4) (rep : Matches M t o r)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (mode : ev2 M o.isB2 = 1) (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl) :
    WAt (ℓ := 7) (fun M' => M' = M) (weight cl) (initialWeight t o z one rp) := by
  intro c M' h rc rs hr hl τ hτ gate hg
  subst M'
  have n : τ.length = 15 := hτ
  have hxlen : (τ ++ rc.map (·.α)).length = 22 := by
    rw [List.length_append,List.length_map,List.Forall₂.length_eq hr,hl,n]
  refine hsA_mono (point_weight y rep gs ks mode hz hone ring hxlen hg) fun w hw => ?_
  have hα : (rs.map (·.α)).length = 7 := by rw [List.length_map,hl]
  have hma : Lvm6.Whir.MA ((rs.map (·.α)).length + 15) (weight cl).2 := by
    rw [hα]; exact MA_weight _ (batch_ma rep y ring)
  rw [wFolds_snd 7 rs _ hl,foldsT_MA _ _ 15 hma]
  have hpad : Lvm6.Whir.padN 22 (rs.map (·.α) ++ τ.map (ev2 M)) = rs.map (·.α) ++ τ.map (ev2 M) := by
    have e : (rs.map (·.α) ++ τ.map (ev2 M)).length = 22 := by
      rw [List.length_append,hα,List.length_map,n]
    exact List.ext_getElem (by simp [Lvm6.Whir.padN,e]) fun i _ h2 => by
      simp only [Lvm6.Whir.padN,List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]
  unfold weight
  dsimp only
  rw [hpad,List.drop_left' hα,List.take_left' hα,hw,List.map_append,rndsRep_alpha hr]
end Trial.Entry.Child76.Refine
end
end
