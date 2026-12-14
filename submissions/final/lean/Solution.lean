-- H19 physical correspondence and release binding. Based on #140 G3R24Claims.
import R16Regions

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


-- Instantiate the checked PHIV10 split and PHIV11 difference plans of the compact terminal
-- for the H19 class order. The untrusted indices are hints. All checks and fallbacks remain active.
namespace Lvm6.V
open Lvm
def gatherHintsH : String :=
  "1 0 5 0 4;2 1 3 0 7;3 1 3 0 6;5 0 6 0 6;7 1 2 0 8;8 0 7 0 3;11 0 7 0 4;12 0 5 0 4"

def gatherHintH (i : ℕ) : Option (Bool × ℕ × Bool × ℕ) :=
  (gatherHintsH.splitOn ";").findSome? fun e =>
    match (e.splitOn " ").map String.toNat! with
    | [j, rx, wx, ry, wy] => if j = i then some (rx == 1, wx, ry == 1, wy) else none
    | _ => none

/-- The load-time build of the splits and their kernel segments. -/
def PT.buildGSH (P : PT) : Array (ℕ × ℕ) × Array (ℕ × ℕ) × Array GS := Id.run do
  let mut segM : Array (ℕ × ℕ) := #[]
  let mut segB : Array (ℕ × ℕ) := #[]
  let mut sps : Array GS := #[]
  for i in [0:P.gk.size] do
    let g := P.gk.getD i default
    match gatherHintH i with
    | some (rx, wx, ry, wy) =>
      let sp := GS.build g rx wx ry wy
      let a := gsSeg segM (sp.segXI g.l)
      let c := gsSeg a.1 (sp.segXO g.l)
      segM := c.1
      let d := gsSeg segB sp.segYI
      let e := gsSeg d.1 sp.segYO
      segB := e.1
      sps := sps.push { sp with kxi := a.2, kxo := c.2, kyi := d.2, kyo := e.2 }
    | none => sps := sps.push default
  return (segM, segB, sps)

/-- **PHIV10: the gather plan** (point independent: bind it once as a closed definition). -/
def PT.prepareGatherH (P : PT) : GP :=
  let r := P.buildGSH
  GP.ofSps P r.1 r.2.1 r.2.2

theorem PT.prepareGatherH_wf (P : PT) : P.prepareGatherH.wf P := GP.ofSps_wf _ _ _ _



-- All nonempty, paired buckets at width 11. BP.ok still checks every node.
def bucketHintsH (p : PT) : String :=
  String.intercalate ";" (p.cls.zipIdx.toList.flatMap fun (k,i) =>
    if k.a == 11 && k.bb == 12 then
      [1,3,5,7].filterMap fun β =>
        if (k.t0.fc.bk.getD β default).gk.size == 0 then none else some s!"{i} {β} 9999"
    else [])

def PT.prepareBucketH (P : PT) : BP :=
  let bp := P.buildBP (bucketHintsH P)
  if bp.ok then bp else ⟨#[], P.cls.map fun k => prepareClass k #[]⟩

theorem PT.prepareBucketH_wf (P : PT) : P.prepareBucketH.wf P := by
  unfold PT.prepareBucketH
  dsimp only
  split
  · rename_i h
    refine ⟨?_, h⟩
    unfold PT.buildBP
    dsimp only
    rw [← Array.toList_map, Array.map_map]
    conv_rhs => rw [← Array.zipIdx_map_fst 0 P.cls]
    rfl
  · refine ⟨?_, ?_⟩
    · rw [← Array.toList_map, Array.map_map]
      exact congrArg Array.toList (Array.map_id' _)
    · simp [BP.ok, CE.ok, prepareClass]


end Lvm6.V
-- H19. Factor each 11 × 11 bit slot/word pair into a single 12-bit low
-- kernel and a single 10-bit high kernel. Different classes share the products.
-- A table is used only after checking its full multiset of index pairs.
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
namespace Joint

def pair (e : ℕ × ℕ) : ℕ × ℕ :=
  (e.1 / 64 + 32 * (e.2 / 64), e.1 % 64 + 64 * (e.2 % 64))

def fit (e : ℕ × ℕ) : Bool := decide (e.1 < 2048 ∧ e.2 < 2048)

def liftK (x y : List FE2) := kerF (x.take 6 ++ y.take 6)
def hiK (x y : List FE2) := kerF (x.drop 6 ++ y.drop 6)

theorem readJoined (x y : List FE2) (i j : ℕ) (hx : i < 2^x.length) (hy : j < 2^y.length) :
    (kerF (x ++ y)).getD (i + 2^x.length * j) 0 = eqAtF x i * eqAtF y j := by
  have hh : i + 2 ^ x.length * j < 2 ^ (x ++ y).length := by
    rw [List.length_append, pow_add]
    calc
      _ < 2 ^ x.length * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  rw [kerF_getD _ _ hh, eqAtF_append, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [eqAtF_mod x (i + 2^x.length * j), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem factor (x y : List FE2) (hx : x.length = 11) (hy : y.length = 11)
    (e : ℕ × ℕ) (he : fit e = true) :
    (hiK x y).getD (pair e).1 0 * (liftK x y).getD (pair e).2 0 = eqAtF x e.1 * eqAtF y e.2 := by
  simp only [fit, decide_eq_true_eq] at he
  have ax : 2^(x.take 6).length = 64 := by simp [hx]
  have ay : 2^(y.take 6).length = 64 := by simp [hy]
  have bx : 2^(x.drop 6).length = 32 := by simp [hx]
  have by' : 2^(y.drop 6).length = 32 := by simp [hy]
  have low := readJoined (x.take 6) (y.take 6) (e.1%64) (e.2%64) (by rw [ax];omega) (by rw [ay];omega)
  have high := readJoined (x.drop 6) (y.drop 6) (e.1/64) (e.2/64) (by rw [bx];omega) (by rw [by'];omega)
  rw [ax] at low
  rw [bx] at high
  have splitAt (l : List FE2) (hl : 2^(l.take 6).length = 64) (n : ℕ) :
      eqAtF l n = eqAtF (l.take 6) (n%64) * eqAtF (l.drop 6) (n/64) := by
    have h := eqAtF_append (l.take 6) (l.drop 6) n
    rw [List.take_append_drop, eqAtF_mod (l.take 6) n, hl] at h
    exact h
  simp only [hiK, liftK, pair, high, low]
  rw [splitAt x ax, splitAt y ay]
  ac_rfl

def load (n : BN) : Option FBk :=
  let es := n.E
  let ds := (es.map pair).mergeSort lexP
  let b := mkDelta ds
  if es.all fit && b.directPairs.mergeSort lexP == ds then some b else none

def value (x y : List FE2) (u v : Array FE2) (n : BN) (hint : Option FBk) : FE2 :=
  match hint with
  | some b => b.directSum (fun i => u.getD i 0) (fun j => v.getD j 0)
  | none => eSum n.E (eqAtF x) (eqAtF y)

theorem value_eq (x y : List FE2) (hx : x.length = 11) (hy : y.length = 11) (n : BN) :
    value x y (hiK x y) (liftK x y) n (load n) = eSum n.E (eqAtF x) (eqAtF y) := by
  unfold load
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [value, FBk.directSum_eq]
    rw [← eSum_perm (List.mergeSort_perm _ lexP), h.2, eSum_perm (List.mergeSort_perm _ lexP)]
    unfold eSum
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun e he => factor x y hx hy e (List.all_eq_true.mp h.1 e he))
  · rfl

def values (bp : BP) (cache : Array (Option FBk)) (x y : List FE2) : Array FE2 :=
  let u := hiK x y
  let v := liftK x y
  (Array.range bp.ns.size).map fun i => value x y u v (bp.ns.getD i default) (cache.getD i none)

theorem values_eq (bp : BP) (hok : bp.ok = true) (x y : List FE2) (hx : x.length = 11) (hy : y.length = 11) :
    values bp (bp.ns.map load) x y = bp.vals (eqAtF x) (eqAtF y) := by
  have hv := bp.vals_spec (Bool.and_eq_true_iff.mp hok).1 (eqAtF x) (eqAtF y)
  apply Array.ext
  · simpa [values] using hv.1.symm
  · intro i h1 h2
    have hi : i < bp.ns.size := by rwa [hv.1] at h2
    rw [hv.2 i h2]
    simp only [values, Array.getElem_map, Array.getElem_range]
    rw [getD_map_lt _ _ _ default none hi]
    exact value_eq x y hx hy _
end Joint
end Lvm6.V

namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

-- Use the same factorization for the 11-bit unit gathers. Keep the unsplit
-- path for non-unit groups and any failure of the finite multiset check.
def GK.unitPlan (g : GK) (h : ℕ) : Option FBk :=
  if g.unitG h then
    let es := g.pairs h
    let ds := (es.map Joint.pair).mergeSort lexP
    let f := mkDelta ds
    if es.all Joint.fit && f.directPairs.mergeSort lexP == ds then some f else none
  else none

def GK.groups (g : GK) := (Array.range g.gh.size).map g.unitPlan

theorem GK.checkedGroup (g : GK) (h : ℕ) (f : FBk) (hf : g.groups.getD h none = some f)
    (x y : List FE2) (hx : x.length = 11) (hy : y.length = 11)
    (xlo : ℕ → FE2) (hk : ∀ i, xlo i = eqAtF x i) :
    f.directSum (fun i => (Joint.hiK x y).getD i 0) (fun j => (Joint.liftK x y).getD j 0) =
    sumU (g.colU xlo (fun i => (kerF y).getD i 0)) (g.go.getD h 0) (g.go.getD (h+1) 0) := by
  have hh : h < g.gh.size := by
    by_contra h'
    simp [groups,Array.getD,h'] at hf
  have ht : g.unitPlan h = some f := by
    simpa [groups, Array.getD, hh] using hf
  unfold unitPlan at ht
  split at ht
  · rename_i hu
    dsimp only at ht
    split at ht
    · rename_i he
      injection ht with ht'
      subst f
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [GK.unit_col _ _ _ _ hu, FBk.directSum_eq, ← eSum_perm (List.mergeSort_perm _ lexP), he.2,
        eSum_perm (List.mergeSort_perm _ lexP)]
      unfold eSum
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun e hem => ?_)
      have hl := List.all_eq_true.mp he.1 e hem
      have hy' : e.2 < 2^y.length := by
        simp only [Joint.fit,decide_eq_true_eq] at hl
        rw [hy]
        exact hl.2
      rw [hk,kerF_getD _ _ hy']
      exact Joint.factor x y hx hy e hl
    · contradiction
  · contradiction

@[specialize] def GK.gatherJ (g : GK) (fast : Bool) (tabs : Array (Option FBk)) (u v : Array FE2)
    (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  let cache := if fast then g.cache9 xlo else #[]
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 >>> g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0))
      (match tabs.getD h none with
       | some f => f.directSum (fun i => u.getD i 0) (fun i => v.getD i 0)
       | none => sumU (fun c => if fast then g.col9 xlo ylo cache c else g.colU xlo ylo c) (g.go.getD h 0)
          (g.go.getD (h + 1) 0)))
      r.2.2.1 r.2.2.2)

theorem GK.gatherJ_eq (g : GK) (fast : Bool) (hf : fast = g.check9)
    (x y : List FE2) (hx : x.length = 11) (hy : y.length = 11)
    (fa xlo xhi yhi : ℕ → FE2) (hk : ∀ i, xlo i = eqAtF x i) :
    g.gatherJ fast g.groups (Joint.hiK x y) (Joint.liftK x y) fa xlo xhi (fun i => (kerF y).getD i 0) yhi =
    g.valW8 fa xlo xhi (fun i => (kerF y).getD i 0) yhi := by
  unfold GK.gatherJ GK.valW8
  dsimp only
  rw [sumArrU_eq, sumArrU_eq]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [fin_m2U_eq, fin_m2U_eq]
  congr 1
  rw [sumU_eq, sumU_eq]
  refine congrArg List.sum (List.map_congr_left fun h _ => ?_)
  rw [fin_m2U_eq, fin_m2U_eq]
  congr 1
  split
  · exact GK.checkedGroup g h _ (by assumption) x y hx hy _ hk
  · rw [sumU_eq, sumU_eq]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    split
    · rename_i hfa
      exact GK.col9_fin g _ _ (hf ▸ hfa) c
    · rfl

abbrev GTable := Array (GE × Array (Option FBk))
def GP.jtabs (gp : GP) : GTable := gp.es.map fun e =>
  (e, if e.g.l = 11 then e.g.groups else #[])


@[specialize] def PT.kvalJ (P : PT) (gp : GP) (jt : GTable) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (K11 B11 MH BH : Array FE2) : FE2 :=
  let u := Joint.hiK (m.take 11) (b.take 11)
  let v := Joint.liftK (m.take 11) (b.take 11)
  let MHp := kpair (m.drop 11) MH
  let BHp := kpair (b.drop 11) BH
  let KM := gp.segM.map (kerSeg m K11)
  let KB := gp.segB.map (kerSeg b B11)
  P.ak.foldl (fun s k => s + k.valK8 fa m b fw ka kb mt sm sb B11 MHp BHp) 0 +
    P.str.foldl (fun s F =>
      let K := F.p + F.n
      let sK := 1 <<< (11 - K)
      s + F.valGS8 fa (sufTs m sm MHp K sK) (sufL b sb F.n) (sufH b sb BHp F.n) (sufM F.n) m b) 0 +
    jt.foldl (fun s z =>
      let e := z.1
      let g := e.g
      let xt := ka.getD g.l (#[], 0)
      if e.on then
        let sp := e.sp
        let XI := KM.getD sp.kxi #[]
        let XO := KM.getD sp.kxo #[]
        let YI := KB.getD sp.kyi #[]
        let YO := KB.getD sp.kyo #[]
        s + g.valW10 e.fast sp fa (fun i => klG xt i fun _ => eqAtM (m.take g.l) i) (sufT m sm MHp g.l)
          (fun w => B11.getD w 0) (fun v => klG BHp v fun _ => eqAtM (b.drop 11) v)
          (fun i => XI.getD i 0) (fun i => XO.getD i 0) (fun i => YI.getD i 0) (fun i => YO.getD i 0)
      else if g.l = 11 then
        s + g.gatherJ e.fast z.2 u v fa (fun i => klG xt i fun _ => eqAtM (m.take g.l) i) (sufT m sm MHp g.l)
          (fun w => B11.getD w 0) (fun v => klG BHp v fun _ => eqAtM (b.drop 11) v)
      else
        s + g.valW9 e.fast fa (fun i => klG xt i fun _ => eqAtM (m.take g.l) i) (sufT m sm MHp g.l)
          (fun w => B11.getD w 0) (fun v => klG BHp v fun _ => eqAtM (b.drop 11) v)) 0 +
    P.bk.foldl (fun s k => s + k.valW8 fa m b) 0


theorem PT.kvalJ_eq (P : PT) (gp : GP) (hwf : gp.wf P) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (K11 B11 MH BH : Array FE2) (hm : m.length = 20) (hb : b.length = 21)
    (hB : B11 = kerF (b.take 11))
    (hka : ∀ l i, klG (ka.getD l (#[], 0)) i (fun _ => eqAtM (m.take l) i) = eqAtF (m.take l) i) :
    P.kvalJ gp gp.jtabs fa m b fw ka kb mt sm sb K11 B11 MH BH = P.kval10 gp fa m b fw ka kb mt sm sb K11 B11 MH BH := by
  unfold PT.kvalJ PT.kval10
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  rw [← Array.foldl_toList, ← Array.foldl_toList, GP.jtabs, Array.toList_map, List.foldl_map]
  refine foldl_congr_mem10 _ _ _ _ fun s e he => ?_
  have hf := (hwf.2 e he).1
  dsimp only
  by_cases hon : e.on = true
  · simp only [hon,if_true]
  simp only [if_neg hon]
  by_cases hl : e.g.l = 11
  · simp only [if_pos hl]
    rw [hf,GK.valW9_eq,hB]
    exact congrArg (s+·) (GK.gatherJ_eq _ _ rfl _ _ (by simp [hm]) (by simp [hb]) _ _ _ _ (by intro i; rw [hka,hl]))
  · simp only [if_neg hl]

@[specialize] def PT.evalWJ (P : PT) (gp : GP) (bp : BP) (hints : Array (Option FBk)) (jt : GTable) (m b : List FE2) (fa fs fcv fw : ℕ → FE2)
    (K11 B12 B11 MH BH : Array FE2)
    (st : ℕ → ℕ) (sh sl : ℕ → FE2) (ct : ℕ → ℕ) (ch cl : ℕ → FE2) (ot : ℕ → ℕ) (oh ol : ℕ → FE2) : FE2 :=
  let ka := kTabG (fun k => (m.take k).length) (gKa m K11) (P.cls.toList.map CTpl.a ++
    (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none) ++ P.gk.toList.map GK.l)
  let kb := kTabG (fun k => (b.take k).tail.length) (gKb b B12)
    (P.cls.toList.map CTpl.bb ++ P.ak.toList.flatMap fun k => k.ds.toList.filter (· ≤ 12))
  let mt := segTab (midSeg b) (P.ak.toList.flatMap fun k => k.ds.toList.filter (12 < ·))
  let sm := kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ((P.ak.toList.map fun k => k.a + k.L) ++
    P.gk.toList.map GK.l ++ P.str.toList.map fun F => F.p + F.n)
  let sb := kTabG (fun k => (sfSeg b k).length) (gSf b B11 BH)
    (P.ak.toList.flatMap (fun k => k.ds.toList.map (· + k.L)) ++ P.str.toList.map SRunF.n)
  let BV := Joint.values bp hints (m.take 11) (b.take 12).tail
  let cached := primarySingles fa m b ka kb 6 6 diagonalSingles
  bp.cs.foldl (fun s e => s + e.k.val11 fa m b ka kb fcv fw (hwB b BH) (lwB B11) e.ids BV
    (e.singles fa m b ka kb cached)) 0 +
    P.kvalJ gp jt fa m b fw ka kb mt sm sb K11 B11 MH BH +
    rsumR P.rest fa (twT b) fs fcv (fun c => fw (2 * c + 1) + KT.mX (fw (2 * c + 2))) fw st sh sl ct ch cl ot oh ol m b.tail (· / 2048)
      (hwB b BH) (lwB B11) +
    P.rk.valW fa fs fw fcv (twT b)


theorem PT.evalWJ_eq (P : PT) (gp : GP) (bp : BP) (hbp : bp.ok = true) (hgp : gp.wf P) (m b : List FE2) (fa fs fcv fw : ℕ → FE2)
    (K11 B12 B11 MH BH : Array FE2)
    (st : ℕ → ℕ) (sh sl : ℕ → FE2) (ct : ℕ → ℕ) (ch cl : ℕ → FE2) (ot : ℕ → ℕ) (oh ol : ℕ → FE2)
    (hm : m.length = 20) (hb : b.length = 21) (hK : K11 = kerF (m.take 11)) (hB : B12 = kerF (b.take 12).tail) (hB11 : B11 = kerF (b.take 11)) :
    P.evalWJ gp bp (bp.ns.map Joint.load) gp.jtabs m b fa fs fcv fw K11 B12 B11 MH BH st sh sl ct ch cl ot oh ol =
      P.evalW11 gp bp m b fa fs fcv fw K11 B12 B11 MH BH st sh sl ct ch cl ot oh ol := by
  have hx (ks : List ℕ) :
      let k := (kTabG (fun t => (m.take t).length) (gKa m K11) ks).getD 11 (#[], 0)
      (fun i => klM k.1 k.2 (m.take 11) i) = eqAtF (m.take 11) := by
    dsimp only
    funext i
    rw [klM_eq,kTabG_congr _ _ _ _ (gKa_eq m K11 hK)]
    exact ktFS2_eq m ks K11 hK 11 i
  have hy (ks : List ℕ) :
      let k := (kTabG (fun t => (b.take t).tail.length) (gKb b B12) ks).getD 12 (#[], 0)
      (fun i => klM k.1 k.2 (b.take 12).tail i) = eqAtF (b.take 12).tail := by
    dsimp only
    funext i
    rw [klM_eq,kTabG_congr _ _ _ _ (gKb_eq b B12 hB)]
    exact kbTabS_ok b ks B12 hB 12 i
  unfold PT.evalWJ PT.evalW11
  dsimp only
  rw [Joint.values_eq bp hbp _ _ (by simp [hm]) (by simp [hb])]
  rw [hx,hy]
  rw [PT.kvalJ_eq P gp hgp _ _ _ _ _ _ _ _ _ _ _ _ _ hm hb hB11 (kaTab_klG m K11 hK _)]

def PT.evalJ (P : PT) (gp : GP) (bp : BP) (hints : Array (Option FBk)) (jt : GTable) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let m := (pt.drop 2).take 20
    let b := pt.drop 22
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let sm := mkSEqF m
    let st := mkSEqF b.tail
    let sb := mkSEqF b
    P.evalWJ gp bp hints jt m b (fun o => if h : o < at4.size then at4[o] else eqAtF a o) (fun x => sm.atI m x)
      (fun c => st.atI b.tail c) (fun y => sb.atI b y) sm.lo st.lo sb.lo sm.hi sb.hi (fun i => atT sm i)
      (fun t => atH sm t) (fun i => atL sm m i) (fun i => atT st i) (fun t => atH st t) (fun i => atL st b.tail i)
      (fun c => odT sb c) (fun t => atH sb t) (fun c => odL sb b c)
  else ((P.ents.map toIdx).map fun e => e.1 * eqAtF pt e.2).sum


theorem PT.h19_eval (p : PT) :
    p.evalJ p.prepareGatherH p.prepareBucketH (p.prepareBucketH.ns.map Joint.load) p.prepareGatherH.jtabs = p.eval11 p.prepare10 p.prepare11 := by
  funext pt
  rw [PT.eval11_wf p _ _ (PT.prepare10_wf _) (PT.prepare11_wf _),
    ← PT.eval11_wf p _ _ (PT.prepareGatherH_wf _) (PT.prepareBucketH_wf _)]
  unfold PT.evalJ PT.eval11
  split
  · rename_i hl
    dsimp only
    refine PT.evalWJ_eq _ _ _ (PT.prepareBucketH_wf p).2 (PT.prepareGatherH_wf p) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp [hl]) (by simp [hl]) rfl ?_ rfl
    change kerF ((pt.drop 22).tail.take 11) = kerF (((pt.drop 22).take 12).tail)
    cases pt.drop 22 <;> rfl
  · rfl

#print axioms PT.h19_eval
end Lvm6.V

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
  gp : GP
  bp : BP
  hints : Array (Option FBk)
  jt : GTable
  pieces : List PieceFast
  flag : Bool

def precompute (d : Payload) (ti : TInst6) (flag : Bool) : Prepared :=
  ⟨ti, ti.mbT.map (Fold.moveTab 0) ++ ti.mbT.map (Fold.moveTab 1), d.pt, d.pt.prepareGatherH, d.pt.prepareBucketH, d.pt.prepareBucketH.ns.map Joint.load, d.pt.prepareGatherH.jtabs,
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
  let ev := p.pt.evalJ p.gp p.bp p.hints p.jt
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
  simp only [prepare,precompute,Fold.eval,PT.h19_eval]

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


