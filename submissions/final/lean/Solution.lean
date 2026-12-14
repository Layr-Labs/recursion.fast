-- H19 physical correspondence and release binding. Based on #140 G3R24Claims.
import R16Regions
import R16Merge

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
namespace Lvm6.Node.R14
open Lvm6.H19
open Lvm6.Ty (L6)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Fin
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24)
open R9T24


theorem plainList {P : Mem → Prop} {gs : List (List C2 → Cell → BM C2)} {cs : List StackClaim6}
    (h : List.Forall₂ (fun G cl => QC.ClaimAt P cl G) gs cs) :
    List.Forall₂ (fun G cl => Ladder.At24 P cl G) gs cs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (at_plain h) ih

theorem placed {Ti : Ty.TInst6} (good : regionOK Ti = true) : Deck Ti := by
  intro M o _ z one tv mo h c0 ot os lk sizes hok hlay hcom hks hz hone hmo hry h0 hT hS hK hpt hps rp
  -- the record's fields
  have eZ0 : (inpReal24 o Ti.lay z one tv mo).z0 = inpD24.z0 := by simp only [inpReal24]
  have eTX : (inpReal24 o Ti.lay z one tv mo).treeX = o.tree.en.2.1 := by simp only [inpReal24]
  have eTR : (inpReal24 o Ti.lay z one tv mo).tRho = o.tree.hd.ρ := by simp only [inpReal24]
  have eSX : (inpReal24 o Ti.lay z one tv mo).spX = o.sp.pt ++ QC.bitC z one 6 5 := by simp only [inpReal24]
  have eRS : (inpReal24 o Ti.lay z one tv mo).rS = o.sp.r := by simp only [inpReal24]
  have eRM : (inpReal24 o Ti.lay z one tv mo).rhoM = o.sp.ϱm := by simp only [inpReal24]
  have eRP : (inpReal24 o Ti.lay z one tv mo).rhoP = o.link.shift := by simp only [inpReal24]
  have eLL : (inpReal24 o Ti.lay z one tv mo).lamL = o.link.kchal.drop 13 := by simp only [inpReal24]
  have eRY : (inpReal24 o Ti.lay z one tv mo).rY = o.ty.wire.ry := by simp only [inpReal24]
  have eRR : (inpReal24 o Ti.lay z one tv mo).rrc = o.ty.relay.rr := by simp only [inpReal24]
  have eSB : (inpReal24 o Ti.lay z one tv mo).sigB = Dep.sigBgOf Ti.lay := by simp only [inpReal24]
  have eCQ : (inpReal24 o Ti.lay z one tv mo).comQs = QC.regQs (regsOf24 Ti.lay .com) := by
    simp only [inpReal24]
  have eKQ : (inpReal24 o Ti.lay z one tv mo).ksQs = QC.regQs (regsOf24 Ti.lay .ks) := by
    simp only [inpReal24]
  have eMB : (inpReal24 o Ti.lay z one tv mo).mbP = mo.1 := by simp only [inpReal24]
  -- the representations
  obtain ⟨⟨-, hρ, -⟩, -, -, hpT, -⟩ := hT
  obtain ⟨hr, -, hϱs, -, hpS, -⟩ := hS
  obtain ⟨hkc, hsft, -, -⟩ := hK
  obtain ⟨⟨bs, bg, -, hfσ, -, hwσ⟩, -, -⟩ := hlay
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hpt' : ot.en.pt.length = 24 := hpt
  have hps' : (SP.spSP placement24 os lk).slices.pt.length = 24 := by
    show (os.2.2.2.pt ++ E2V.bitsF 6 5).length = 24
    rw [List.length_append, hps, E2V.bitsF_length]
  have hlog : ∀ s, ∀ p ∈ regsOf24 Ti.lay s, p.1.log ≤ (o.ty.wire.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hry]
    exact QD.ok_log hok r (List.mem_filter.mp hr').1
  have hTX : (inpReal24 o Ti.lay z one tv mo).treeX.map (ev2 M) = ot.en.pt := by rw [eTX, hpT]
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG inpD24.z0) := by
    intro c' M' hP x gate _
    rw [hP]
    refine hsA_of_hs (hs_mono (QC.hs_eqClaimG inpD24.z0 x gate) fun r hr ↦ ?_)
    rw [hr, h0]
  have hcs := csOf24_eq M rp (treeColsOut24 18 h ot).slices (SP.spSP placement24 os lk).slices c0
    (treeColsOut24 18 h ot) (mapped (SP.spSP placement24 os lk))
    ((Ty.claimsOnStackAt 14 (tyClaims24 Ti L6 M o)).map cut) (by simp [treeColsOut24, treeCols24])
  have hr13 : os.1.length = 13 := by rw [← hr, List.length_map]; exact sizes.1
  have hr19 : (os.1 ++ os.2.2.1.ϱm).length = 19 := by
    rw [List.length_append,hr13,← hϱs,List.length_map,sizes.2.1]
  have hs13 : lk.2.1.1.length = 13 := by rw [← hsft,List.length_map]; exact sizes.2.2
  have ep (M' : Mem) (hM : M' = M) :
      (inpReal24 o Ti.lay z one tv mo).lamL.map (ev2 M') = lk.1.drop 13 ∧
      (inpReal24 o Ti.lay z one tv mo).rhoP.map (ev2 M') = lk.2.1.1 := by
    rw [hM]; exact ⟨by rw [eLL,List.map_drop,hkc],by rw [eRP,hsft]⟩
  have pair := lanePairs (· = M) _ _ _ _ (lk.2.2.getD 0 0) (lk.2.2.getD 1 0) (lk.2.2.getD 3 0) ep
  refine ⟨?_, ?_⟩
  · rw [hcs]
    simp only [claimGs24, mapped, List.map_append, SP.spSP, tyClaims24, Ty.claimsOnStackAt, Ty.typedClaimsE, Mb.mbClaimsG, List.map_cons,
      List.map_nil, List.map_map, List.cons_append, List.nil_append, List.append_assoc]
    refine .cons ?_ (.cons ?_ (forall₂_app (plainList (treeClaimGs24_ok h (by rw [eTR, hρ]))) (.cons ?_ (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l hl ↦ ?_)
        (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
          (forall₂_map_map _ _ _ fun s hs ↦ ?_))))))))))))))
    -- claim 0
    · rw [eZ0]
      exact at_plain hc0w
    -- the tree's ring claim
    · have hR := QC.ringClaim_ok (· = M) 24 (inpReal24 o Ti.lay z one tv mo).treeX rp.ft rp.gt ot.en.pt
        (List.ofFn (treeColsOut24 18 h ot).slices.s) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hTX, rfl, rfl⟩)
      apply at_plain
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim ot.en.pt.length ot.en.pt _ [] _ _).1 X
      rw [hpt'] <;> rfl
    -- the sponge's ring claim
    · have hSX : (inpReal24 o Ti.lay z one tv mo).spX.map (ev2 M) = (SP.spSP placement24 os lk).slices.pt := by
        rw [eSX, List.map_append, hpS, QC.bitC_map hz hone] <;> rfl
      have hR := QC.ringClaim_ok (· = M) 24 (inpReal24 o Ti.lay z one tv mo).spX rp.fs rp.gs
        (SP.spSP placement24 os lk).slices.pt (List.ofFn (SP.spSP placement24 os lk).slices.s) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hSX, rfl, rfl⟩)
      apply at_plain
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim (SP.spSP placement24 os lk).slices.pt.length (SP.spSP placement24 os lk).slices.pt _ [] _ _).1 X
      rw [hps'] <;> rfl
    · exact at_cut (QC.eqBitsClaim_ok (· = M) _ (os.1 ++ os.2.2.1.ϱm) 6 5 os.2.2.1.cout
        (fun _ hM => by rw [hM,eRS,eRM,List.map_append,hr,hϱs])) (projectBits outMove hr19)
    · exact at_cut (QC.eqBitsClaim_ok (· = M) _ os.1 _ 11 (os.2.1.getD l 0)
        (fun _ hM => by rw [hM,eRS,hr])) (projectBits (tiedMove hl) hr13)
    · exact at_cut pair.1 (projectY _ _ hs13 _)
    · exact at_cut pair.2.1 (projectIn _ _ hs13 _)
    · exact at_cut (QC.cM_okG 24 17 9 7168 (by decide) (· = M) _ _ (lk.2.2.getD 2 0) _ _ ep) (by
        change Projects (SP.cMP placement24 lk).1 _
        dsimp only [SP.cMP]
        rw [show placement24.split = 7168 by rfl, show placement24.recOff = 2^18*14 by rfl, show placement24.M = 24 by rfl]
        exact projectM _ _)
    · exact at_cut pair.2.2 (projectX _ _ hs13 _)
    · exact at_cut (pairRelay (· = M) _ (o.ty.relay.rr.map (ev2 M)) (ev2 M o.ty.relay.vR)
        (fun _ hM => by rw [hM,eRR])) (projectRelay _ _)
    · rw [eSB,hσb]
      exact sigPhysical hok hfσ hwσ _ (o.ty.wire.ry.map (ev2 M)) _
        (by rw [List.length_map,hry];decide) (by rw [eRY])
    · have hg := regPhysical hcom (inpReal24 o Ti.lay z one tv mo).rY _ ((o.ty.wire.rv.map (ev2 M)).getD 0 0)
        (hlog .com) (M := M) (by rw [eRY]) id (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
      rw [show moveReg id = id from rfl,List.map_id,← eCQ] at hg
      exact hg
    · rw [eKQ]
      exact regPhysical hks _ _ _ (hlog .ks) (by rw [eRY]) movedAt
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
    -- claims 50–52
    · have hp : QC.partsV M (Dep.mbQs (inpReal24 o Ti.lay z one tv mo) s) =
          Mb.mbPartsG Ti.mbT (Mb.busResG Ti.mbT (QD.busOf M o.ty.mb)) s := by
        have gd : ∀ (l : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2))) (i : ℕ),
            QC.partsV M (l.getD i []) = (l.map (QC.partsV M)).getD i [] := by
          intro l i
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases l[i]? <;> rfl
        rw [Dep.mbQs, eMB, gd, hmo]
        exact QC.getD_range_map _ _ (List.mem_range.mp hs)
      exact mbPhysical good _ hs _ hp _
  · rw [hcs]
    refine MA_rot (isMA_batch _ _ fun cl hcl ↦ ?_) 24 7
    simp only [List.mem_cons, List.mem_append] at hcl
    rcases hcl with rfl | rfl | hcl | rfl | hcl | hcl
    · exact (fun ν ↦ (isMA_eqPt _ ν).congr (fun p _ ↦ h0 p))
    · exact isMA_ringOf _ _ _
    · simp only [treeColsOut24, List.mem_map] at hcl
      obtain ⟨c', -, rfl⟩ := hcl
      exact (fun ν ↦ isMA_eqPt _ ν)
    · exact isMA_ringOf _ _ _
    · change cl ∈ (SP.spSP placement24 os lk).claims.map cut at hcl
      obtain ⟨d0,hd0,rfl⟩ := List.mem_map.mp hcl
      apply cutMA
      simp only [SP.spSP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hd0
      rcases hd0 with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact (fun ν ↦ isMA_eqPt _ ν)
      · exact (fun ν ↦ isMA_eqPt _ ν)
      all_goals
        intro ν
        dsimp only [SP.cYP, SP.cInP, SP.cMP, SP.cXP]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · obtain ⟨d0,hd0,rfl⟩ := List.mem_map.mp hcl
      apply cutMA
      simp only [tyClaims24, Ty.claimsOnStackAt, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hd0
      rcases hd0 with (rfl | rfl) | ((rfl | rfl) | hcl)
      · exact isMA_above _ (isMA_above _ (isMA_eqEvalF _))
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_regClaimE _ _ _ _ _
      · exact isMA_regClaimE _ _ _ _ _
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcl
        unfold Mb.mbClaimsG at hc'
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc'
        exact isMA_above _ (isMA_sumClaimG _ _ _)


#print axioms placed
end Lvm6.Node.R14


-- Assemble the Q description, run the guard and derive the evaluation tables once at badge startup.
namespace Lvm6.H19.Cold
open Lvm6.H19.Deploy Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open Lvm6.Ty (TInst6)
open V.T24 V.T24N Lvm.T Lvm6.Cert

structure Prepared where
  ti : TInst6
  tabs : List Tab
  pt : PT
  plan : Option Tiles.FastPlan
  pieces : List PieceFast
  flag : Bool

def precompute (d : Payload) (ti : TInst6) (flag : Bool) : Prepared :=
  ⟨ti, ti.mbT.map (Fold.moveTab 0) ++ ti.mbT.map (Fold.moveTab 1), d.pt, (Tiles.prepare d.pt).map Tiles.speed,
    (pieceTabB ti .com).map pieceFastOf, flag⟩

def prepare (d : Payload) := precompute d d.ti (Fold.valid d)

def boot : Option Payload → Option Prepared
  | none => none
  | some d =>
    let ti := d.ti
    let flag := ptrOK d.lay && Node.R14.staticOkT24 ti d.pt && hotOK d.lay && regChkB ti
    if flag && regionOK ti then some (precompute d ti flag) else none

def installed := boot actual

def aInst (c : Prepared) : Inst24 := fun x =>
  (c.ti, Cert.pwOfW (QD.pubBase c.ti) (Lvm6.hdrBytes x).toArray, accFix x)

def bInst (c : Prepared) (x : Hdr) : ProgB.InstB :=
  ⟨c.ti, Cert.pwOfW (QD.pubBase c.ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase c.ti) a,
    c.tabs, accFix x⟩

def bpw (c : Prepared) (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase c.ti) a⟩

def bTy (p : Prepared) (_ : Hdr) (o : OutBF) : List FClaim :=
  let c := regClaimTabL p.ti .com p.pieces o.ry2 0
  let f := regGuardB p.ti .sflat o.ry2 0
  let s := regGuardB p.ti .sigma o.ry2 0
  let k := regGuardB p.ti .ks o.ry2 0
  ⟨fun X => c.f X + f.f X + s.f X + k.f X, sumF o.rv⟩ :: o.cl

def dispatch (p : Prepared) : SProg := fun vk c π =>
  let ev := Tiles.fast p.pt p.plan
  if isB π then
    Wire.run p.flag (Subfield32.Fast.FBcB (bInst p) ev (bTy p) (bpw p)) vk c π
  else VS6 shV24 (H19.finish (aInst p) ev P17T24) vk c π

theorem dispatch_eq (d : Payload) : dispatch (prepare d) = Merge.both d := by
  have ha : aInst (prepare d) = H19.data d := by funext x; simp only [aInst,H19.data,prepare,precompute]
  have hb : bInst (prepare d) = Fold.fastInst d := by funext x; simp only [bInst,Fold.fastInst,prepare,precompute,Fold.tabs]
  have hc : bTy (prepare d) = Fold.typed d := by funext x y; simp only [bTy,Fold.typed,Fold.fastClaims,prepare,precompute]
  have hp : bpw (prepare d) = Fold.pw d := by funext x y z; simp only [bpw,Fold.pw,prepare,precompute]
  funext vk c π
  unfold dispatch Merge.both
  rw [ha,hb,hc,hp]
  simp only [Wire.choose,Fold.finish,verify]
  simp only [prepare,precompute,Fold.eval]

def serve : Option Prepared → SProg
  | none => W.VSoff
  | some p => dispatch p

end Lvm6.H19.Cold


namespace Lvm6.H19.Merge
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert
open Lvm6.Ty (phiVarsE)
open Lvm6.H19.Deploy Linked Lvm6.CompactB
open Lvm6.Subfield32.Snd (ExtB RGB)
open Lvm6.Subfield32.Deployed (IDB)
open scoped NNReal ENNReal

def ready : Option Payload → SProg
  | none => W.VSoff
  | some d => if Fold.valid d && regionOK d.ti then both d else W.VSoff

def active19 : SProg := ready actual
def submission19 : Submission := entry (Cold.serve Cold.installed)

theorem hot_eq (o : Option Payload) : Cold.serve (Cold.boot o) = ready o := by
  cases o with
  | none => rfl
  | some d =>
    change Cold.serve (if Fold.valid d && regionOK d.ti then some (Cold.prepare d) else none) = _
    rw [ready]
    split
    · exact Cold.dispatch_eq d
    · rfl

theorem certified19 : CertificateR XB.declared6B submission19 := by
  rw [submission19,Cold.installed,hot_eq]
  change CertificateR XB.declared6B (entry active19)
  rw [entry_eq]
  have hc := computes_exe active19
  have hsz := actual_headroom.1
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · cases ho : actual with
    | none => exact ksOff active19 (by rw [active19,ho];rfl) vk
    | some d =>
      cases hv : Fold.valid d && regionOK d.ti with
      | false => exact ksOff active19 (by rw [active19,ho,ready,hv];rfl) vk
      | true =>
        rw [show active19 = both d by rw [active19,ho,ready,hv]<;> rfl]
        obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hv
        have hb := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
        exact ksOn ho hf (Node.R14.actual_rows hb (Node.R14.placed hr)) vk
  · rw [show (XB.submissionOfB active19 (exe active19) machine).δ = 0 from
      submissionOf_δ active19 (exe active19) machine]
    exact complete active19 _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB active19 (exe active19) machine).ε =
        (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε active19 (exe active19) machine]; rfl,
      by rw [show (XB.submissionOfB active19 (exe active19) machine).δ = 0 from
        submissionOf_δ active19 (exe active19) machine]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

#print axioms Cold.dispatch_eq
#print axioms hot_eq
#print axioms certified19
end Lvm6.H19.Merge

namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal

/-- The declared claim (rendered): the knowledge error, the completeness error, the verifier query
bound and the fuel `fuel_base + fuel_per_word · t` for an input tape of `t` words. -/
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 281474976710656 + 8192 * t


def submission : Submission := Lvm6.H19.Merge.submission19

theorem certified : CertificateR declared submission := Lvm6.H19.Merge.certified19

#print axioms certified
#print axioms submission
end RecursionFast.Challenge


