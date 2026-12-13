import End26
import Replay26
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Fast.B26
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

open Lvm6.QD (TyLayOk StreamRegs6)
open _root_.Wide
theorem ladB_lit : Lvm6.Subfield32.Deployed.B26.ladB = .mid Lvm6.Subfield32.Deployed.B26.midB0L (.mid Lvm6.Subfield32.Deployed.B26.midB1 (.fin Lvm6.Subfield32.Deployed.B26.finB)) := rfl
theorem padDB_map (x : List FE2) : Lvm6.Subfield32.Deployed.B26.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Lvm6.Subfield32.Deployed.B26.padDB, padFB]) fun i _ _ => by
    simp only [Lvm6.Subfield32.Deployed.B26.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidWS 4503599627370496 (2 ^ 64) 5269947945457 32 0 16 6 26 23 5 24 4 true fLB1
    (fun y => Lvm6.Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 23 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Lvm6.Whir.MA 23 (Lvm6.Subfield32.Deployed.B26.w₀B (clDec f v)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.B26.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.B26.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => Lvm6.Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    change Lvm6.Whir.transposeWeight (clDec f v).1 ((Lvm6.Subfield32.Deployed.B26.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.B26.padDB (x.map FE2.toE2)).take 6) = _
    rw [padDB_map, ← List.map_drop, ← List.map_take, ← List.map_append]
    dsimp only
    generalize (padFB x).drop 6 ++ (padFB x).take 6 = pt
    have plugZero (point : Fin 23 → FE2) (idx : Fin 23) :
        Lvm6.Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 0 =
          fun pos ↦ FE2.toE2 (Lvm6.Whir.plugCoord point idx 0 pos) := by
      funext pos
      unfold Lvm6.Whir.plugCoord
      split <;> simp only [toE2_zero']
    have plugOne (point : Fin 23 → FE2) (idx : Fin 23) :
        Lvm6.Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 1 =
          fun pos ↦ FE2.toE2 (Lvm6.Whir.plugCoord point idx 1 pos) := by
      funext pos
      unfold Lvm6.Whir.plugCoord
      split <;> simp only [toE2_one']
    simp only [Lvm6.Whir.transposeWeight, Lvm6.Whir.transposeAt, Lvm6.Whir.splitCoord, clDec, ← toE2_getD,
      List.map_ofFn, Function.comp_def, plugZero, plugOne, FE2.ofE2_toE2, toE2_add', toE2_mul', toE2_one']

  unfold Lvm6.Subfield32.Deployed.B26.whirPB
  rw [ladB_lit]
  exact tw_midLWS 4503599627370496 (2 ^ 64) 5269947945457 800 32 _ 0 16 6 26 13 4 23 5 24 4 (265715 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_LB1 (Lvm6.Subfield32.Deployed.B26.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Lvm6.Subfield32.Deployed.B26.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Lvm6.Subfield32.Deployed.B26.MA_w₀B c.dec hcl)

def fCommitB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17Bwide).getD 0 default).ht ((levsB P17Bwide).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17Bwide.lvl 0).gOod (2 * P17Bwide.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcF (z.take P17Bwide.M, y), pcF (z.drop P17Bwide.M, y'))

theorem tw_commitB : TwinF (fun c : FClaim × FClaim => (c.1.dec, c.2.dec)) ProgB.commitWide fCommitB := by
  unfold ProgB.commitWide
  refine tw_bind (tw_commit _ _) fun _ => ?_
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_bind (tw_grp _ _ : TwinF _ (grp6 _ _) _) fun z => tw_bind tw_e2Read fun y =>
    tw_bind tw_e2Read fun y' => tw_pure ?_
  rw [pcF_dec, pcF_dec]
  simp only [pcDec, List.map_take, List.map_drop]

def fRestB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pB : List FE2) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyB fun s =>
  VF.bind (fTypedProgB i.Ti ev i.pwA (fun y => i.pwB (pB.map FE2.toE2) (FE2.toE2 y)) i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)
      pB) fun o =>
  VF.guard (decide (2 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17Bwide.J₀))
    (VF.bind (fRingPhaseB P17Bwide s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev : List FE2 → FE2) (hi : InstOkB (iB x) ev) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (pB : List FE2) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17Bwide.M) (h1 : c1.dec.Multiaffine P17Bwide.M) :
    TwinF id (Lvm6.Subfield32.SpecB.B26.restB (iB x) (tyC x) (pB.map FE2.toE2) c0.dec c1.dec) (fRestB (iB x) ev tyF pB c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.B26.restB fRestB
  refine tw_bindRA tw_spongeBodyB hMA.sponge fun s hs => ?_
  have hT := tw_typedProgB hi.ok hi.lay hi.str hi.phi (iB x).pwA ((iB x).pwB (pB.map FE2.toE2))
    (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y))
    (fun _ => rfl) (iB x).tabs ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) pB (iB x).acc _
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2]) rfl
  refine tw_bindRA hT (hMA.typed x _) fun o ho => ?_
  have e : c0.dec :: c1.dec :: ((PhF.dec s).claims ++ tyC x (outBD o)) =
      (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec := by
    simp only [PhF.dec, ← hty o, List.map_cons, List.map_append]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec, c.Multiaffine P17Bwide.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | hc
    · exact h0
    · exact h1
    · exact hs c hc
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17Bwide s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) (hMA.ring _ _ _ hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

/-- **The fast shape-B program** on the header view `x`. -/
def fProgB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitB fun c => fRestB (iB x) ev (tyF x) pB c.1 c.2

theorem tw_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (x : List UInt8) :
    TwinF id (Lvm6.Subfield32.SpecB.B26.progB iB tyC x) (fProgB iB ev tyF (hdrView P17Bwide x)) := by
  unfold Lvm6.Subfield32.SpecB.B26.progB fProgB
  exact tw_bind (tw_e2Reads _) fun pB => tw_bindRA tw_commitB Lvm6.Subfield32.Deployed.B26.commitB_ma fun c h0 =>
    tw_restB iB tyC hMA _ ev (hi _) (tyF _) (hty _) pB c.1 c.2 h0.1 h0.2

/-- The header bytes of a shape-B proof. -/
def FBc (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProgB iB ev tyF (hdrView P17Bwide (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FBc` is the replay decision of `progB`.** -/
theorem FBc_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (π : ByteArray) (acc : List NV) :
    FBc iB ev tyF π acc = Lvm6.Subfield32.SpecB.B26.FBspec iB tyC π acc := by
  unfold FBc Lvm6.Subfield32.SpecB.B26.FBspec
  have hw : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17Bwide)) := hdrBytesB_eq π
  rw [replay_eq, ← List.map_reverse, ← hw]
  have h := tw_progB iB tyC hMA ev hi tyF hty (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgB iB ev tyF (hdrView P17Bwide (hdrBytesB π)) π acc.reverse = u
  generalize replayP (Lvm6.Subfield32.SpecB.B26.progB iB tyC (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

theorem fCommitBB_eq : fCommitBBwide = fCommitB := by
  simp only [fCommitBBwide, fCommitB, pcFB_eq]
theorem fWhirPBB_eq : fWhirPBBwide = fWhirPB := by
  funext f v
  simp only [fWhirPBBwide, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    fProgBBwide iB ev tyF pwS = fProgB iB ev tyF := by
  funext x
  unfold fProgBBwide fProgB fRestBBwide fRestB
  have e : ∀ pB, (fun y => (pwS x pB y).f) = (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :=
    fun pB => funext fun y => h x pB y
  simp only [fTypedProgBBS_eq, e, fCommitBB_eq, fSpongeBodyBB_eq, fTypedProgBB_eq, fRingPhaseBB_eq, fWhirPBB_eq]

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcBwide iB ev tyF pwS = FBc iB ev tyF := by
  funext π acc
  simp only [FBcBwide, FBc, fProgBB_eq iB ev tyF pwS h]
  rfl

end Lvm6.Subfield32.Fast.B26
