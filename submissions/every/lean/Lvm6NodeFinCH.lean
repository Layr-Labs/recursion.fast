-- New for every H(0) (Δ6 step 4): `Lvm6NodeFinC`'s claims and values at the deployed H(0) inputs `inpRealH`,
-- `Lvm6NodeTailHL`'s CC lanes at `inpDH`, `Lvm6NodeTailHS`'s opening layout and `Lvm6NodeFinZ`'s claim 0 (route D).
import Lvm6NodeFinZ
import Lvm6NodeSplitH
import Lvm6NodeBitsH

/-!
# CC's claims at the deployed H(0) inputs (Δ6 step 4, route D)

* **`claimsAt_realH`**, **`vals_realH`** (`claimsAt_real`, `vals_real` with `inpReal` → `inpRealH`, `regsOf` →
  `regsOfH`, `inpD` → `inpDH`): CC's claim gadgets compute the placed claims, and the input cells hold the slice
  and stacked values.
* **`ccLanesBH_true`** (one kernel evaluation, as `ccLanesB_true`): `inpDH`'s ring lane is `aRingH`, its level
  lanes are the opening's `aOH`, and its claim-0 cells are the commitment part's answer and value lanes
  (`partLaneH`). **`layO_eqH`**: the H(0) opening's slots are CC's level layouts at `inpDH`.
* **`SplitAt.claim0Cells`** (`Split.claim0At` generic in the tree part): the commitment's claim is the cells at
  the commitment part's lanes. **`claim0AtH`**: at H(0), the cells `inpDH.z0`, `inpDH.y0`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

variable {c : Ctx} {M : Mem}

/-- **CC's 49 claim gadgets at the deployed H(0) inputs compute the placed claims** (`claimsAt_real` at `inpRealH`,
`regsOfH`, `inpDH`), and the batch is affine in its 22 variables. -/
theorem claimsAt_realH {o : NodeOutE} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6} {ot : K.TreeOut} {os : K.SpOut} {lk : SP.LinkOut}
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (Dep.regsOfH Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (Dep.regsOfH Ti.lay .ks))
    (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (hry : o.ty.wire.ry.length = Lvm.Typed.yVars) (h0 : ∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X)
    (hT : TreeRep M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk)
    (hpt : ot.en.pt.length = 18 + 4) (hps : os.2.2.2.pt.length = 12 + 8) (rp : QC.RingPhC) :
    ClaimsAt (Dep.inpRealH o Ti.lay z one tv) M rp [(K.toS 18 h ot).slices, (SP.spS os lk).slices]
      (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Ty.claimsOnStack (tyClaims Ti M o))) := by
  -- the record's fields
  have eZ0 : (Dep.inpRealH o Ti.lay z one tv).z0 = Dep.inpDH.z0 := by simp only [Dep.inpRealH]
  have eTX : (Dep.inpRealH o Ti.lay z one tv).treeX = o.tree.pt := by simp only [Dep.inpRealH]
  have eTR : (Dep.inpRealH o Ti.lay z one tv).tRho = o.tree.ρ := by simp only [Dep.inpRealH]
  have eSX : (Dep.inpRealH o Ti.lay z one tv).spX = o.sp.pt ++ QC.bitC z one 2 2 := by simp only [Dep.inpRealH]
  have eRS : (Dep.inpRealH o Ti.lay z one tv).rS = o.sp.r := by simp only [Dep.inpRealH]
  have eRM : (Dep.inpRealH o Ti.lay z one tv).rhoM = o.sp.ϱm := by simp only [Dep.inpRealH]
  have eRP : (Dep.inpRealH o Ti.lay z one tv).rhoP = o.link.shift := by simp only [Dep.inpRealH]
  have eLL : (Dep.inpRealH o Ti.lay z one tv).lamL = o.link.kchal.drop 12 := by simp only [Dep.inpRealH]
  have eRY : (Dep.inpRealH o Ti.lay z one tv).rY = o.ty.wire.ry := by simp only [Dep.inpRealH]
  have eSF : (Dep.inpRealH o Ti.lay z one tv).sflatB = Dep.sflatBgOf Ti.lay := by simp only [Dep.inpRealH]
  have eSB : (Dep.inpRealH o Ti.lay z one tv).sigB = Dep.sigBgOf Ti.lay := by simp only [Dep.inpRealH]
  have eCQ : (Dep.inpRealH o Ti.lay z one tv).comQs = QC.regQs (Dep.regsOfH Ti.lay .com) := by
    simp only [Dep.inpRealH]
  have eKQ : (Dep.inpRealH o Ti.lay z one tv).ksQs = QC.regQs (Dep.regsOfH Ti.lay .ks) := by
    simp only [Dep.inpRealH]
  -- the representations
  obtain ⟨-, hρ, -, -, hpT, -⟩ := hT
  obtain ⟨hr, -, hϱs, -, hpS, -⟩ := hS
  obtain ⟨hkc, hsft, -, -⟩ := hK
  obtain ⟨⟨bs, bg, hfsf, hfσ, hwsf, hwσ⟩, -, -⟩ := hlay
  have hsfB : Dep.sflatBgOf Ti.lay = bs := by simp [Dep.sflatBgOf, hfsf]
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hpt' : ot.en.pt.length = 22 := hpt
  have hps' : (SP.spS os lk).slices.pt.length = 22 := by
    show (os.2.2.2.pt ++ E2V.bitsF 2 2).length = 22
    rw [List.length_append, hps, E2V.bitsF_length]
  have hlog : ∀ s, ∀ p ∈ Dep.regsOfH Ti.lay s, p.1.log ≤ (o.ty.wire.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hry]
    exact QD.ok_log hok r (List.mem_filter.mp hr').1
  have hTX : (Dep.inpRealH o Ti.lay z one tv).treeX.map (ev2 M) = ot.en.pt := by rw [eTX, hpT]
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG Dep.inpDH.z0) := by
    intro c' M' hP x gate _
    rw [hP]
    refine hsA_of_hs (hs_mono (QC.hs_eqClaimG Dep.inpDH.z0 x gate) fun r hr ↦ ?_)
    rw [hr, h0]
  have hcs := csOf_eq M rp (K.toS 18 h ot).slices (SP.spS os lk).slices c0 _ (SP.spS os lk)
    (Ty.claimsOnStack (tyClaims Ti M o)) (toS_claims_len h ot)
  refine ⟨?_, ?_⟩
  · rw [hcs]
    simp only [Dep.claimGs, SP.spS, tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons,
      List.map_nil, List.map_map, List.cons_append, List.nil_append, List.append_assoc]
    refine .cons ?_ (.cons ?_ (forall₂_app (tree_ok h (by rw [eTR, hρ]))
      (.cons ?_ (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l _ ↦ ?_)
        (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))))))))
    -- claim 0
    · rw [eZ0]
      exact hc0w
    -- the tree's ring claim
    · have hR := QC.ringClaim_ok (· = M) 22 (Dep.inpRealH o Ti.lay z one tv).treeX rp.ft rp.gt ot.en.pt
        (List.ofFn (K.toS 18 h ot).slices.s) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hTX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim ot.en.pt.length ot.en.pt _ [] _ _).1 X
      rw [hpt'] <;> rfl
    -- the sponge's ring claim
    · have hSX : (Dep.inpRealH o Ti.lay z one tv).spX.map (ev2 M) = (SP.spS os lk).slices.pt := by
        rw [eSX, List.map_append, hpS, QC.bitC_map hz hone] <;> rfl
      have hR := QC.ringClaim_ok (· = M) 22 (Dep.inpRealH o Ti.lay z one tv).spX rp.fs rp.gs
        (SP.spS os lk).slices.pt (List.ofFn (SP.spS os lk).slices.s) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hSX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim (SP.spS os lk).slices.pt.length (SP.spS os lk).slices.pt _ [] _ _).1 X
      rw [hps'] <;> rfl
    -- claim 16
    · exact QC.cOut_ok (· = M) os _ (fun _ hM ↦ by rw [hM]; rw [eRS, eRM, List.map_append, hr, hϱs])
    -- claims 17–41
    · exact QC.cTied_ok (· = M) os l _ (fun _ hM ↦ by rw [hM]; rw [eRS, hr])
    -- claims 42–45
    · exact QC.cY_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cIn_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cM_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cX_ok (· = M) lk _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, List.map_take, hsft]⟩)
    -- claim 46 (`S_flat` on `C_rec`)
    · have hg := QC.sflatClaim_ok (· = M) Ti hok bs hfsf hwsf (Dep.inpRealH o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 1 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← hsfB, ← eSF] at hg
      exact hg
    -- claim 47 (`σ` on `C_rec`)
    · have hg := QC.sigClaim_ok (· = M) Ti hok bg hfσ hwσ (Dep.inpRealH o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 2 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← hσb, ← eSB] at hg
      exact hg
    -- claims 48, 49
    · have hg := QC.regClaim_ok (· = M) Ti .com Ti.comW _ hcom (Dep.inpRealH o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 0 0) (hlog .com) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eCQ] at hg
      exact hg
    · have hg := QC.regClaim_ok (· = M) Ti .ks Ti.ksW _ hks (Dep.inpRealH o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 3 0) (hlog .ks) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eKQ] at hg
      exact hg
  · rw [hcs]
    refine MA_rot (isMA_batch _ _ fun cl hcl ↦ ?_) 22 5
    simp only [List.mem_cons, List.mem_append] at hcl
    rcases hcl with rfl | rfl | hcl | rfl | hcl | hcl
    · exact (fun ν ↦ (isMA_eqPt _ ν).congr (fun p _ ↦ h0 p))
    · exact isMA_ringOf _ _ _
    · simp only [K.toS, List.mem_map] at hcl
      obtain ⟨c', -, rfl⟩ := hcl
      exact (fun ν ↦ isMA_eqPt _ ν)
    · exact isMA_ringOf _ _ _
    · simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hcl
      rcases hcl with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact (fun ν ↦ isMA_eqPt _ ν)
      · exact (fun ν ↦ isMA_eqPt _ ν)
      all_goals
        intro ν
        dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · simp only [tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with (rfl | rfl) | (rfl | rfl)
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_regClaimE _ _ _ _ _
      · exact isMA_regClaimE _ _ _ _ _

/-! ## The values, the shapes, the typed count -/

/-- **`hval` at the deployed H(0) inputs** (`vals_real` at `inpRealH`): the slice values are the cells
`o.tree.s`, `o.sp.s`; the stacked claims' values are `inpRealH`'s `vs` (claim 0's `y₀`, the tree's,
the sponge's, the typed region values). -/
theorem vals_realH {o : NodeOutE} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6} {ot : K.TreeOut} {os : K.SpOut} {lk : SP.LinkOut}
    (hsh : OutShape o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.dd.getD m z))
    (h0 : [c0.2] = Dep.inpDH.y0.map (ev2 M)) (hroot : RootLanes M h)
    (hT : TreeRep M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk) :
    [List.ofFn (K.toS 18 h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
        [(Dep.inpRealH o Ti.lay z one tv).svT.map (ev2 M), (Dep.inpRealH o Ti.lay z one tv).svS.map (ev2 M)] ∧
      (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Ty.claimsOnStack (tyClaims Ti M o))).map (·.2) =
        (Dep.inpRealH o Ti.lay z one tv).vs.map (ev2 M) := by
  obtain ⟨hδ, hρ, hdd, -, -, hsT⟩ := hT
  obtain ⟨-, hv, -, hcs, -, hsS⟩ := hS
  obtain ⟨-, -, -, hvals⟩ := hK
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ x : Cell, ev2 M ⟨x, z.re⟩ = kF (kv M x) := fun x ↦ by rw [QC.ev2_mk, hzk]; rfl
  have eSV : (Dep.inpRealH o Ti.lay z one tv).svT = o.tree.s := by simp only [Dep.inpRealH]
  have eSS : (Dep.inpRealH o Ti.lay z one tv).svS = o.sp.s := by simp only [Dep.inpRealH]
  have eVS : (Dep.inpRealH o Ti.lay z one tv).vs = Dep.inpDH.y0 ++ tv ++
      ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.sp.cout] ++ o.sp.v ++
      o.link.vals ++ [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] := by
    simp only [Dep.inpRealH]
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k ↦ by
    rw [← hz, List.getD_map]
  refine ⟨?_, ?_⟩
  · rw [eSV, eSS]
    show [List.ofFn fun i : Fin 64 ↦ ot.en.s.getD i 0, List.ofFn fun i : Fin 64 ↦ os.2.2.2.s.getD i 0] = _
    rw [ofFn_getD _ _ (by rw [← hsT, List.length_map, hsh.treeS]), ofFn_getD _ _ (by rw [← hsS, List.length_map,
      hsh.spS]), hsT, hsS]
  -- the tree's values
  have eT : (K.toS 18 h ot).claims.map (·.2) = (tv ++
      ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [K.toS, K.treeColsS, K.treeCols, List.map_map, List.map_append, htv,
      List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, ← hdd, ← hρ, ← hδ, ← hzk, List.getD_map, gE]
      ring
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← hdd, gE]
    · refine List.map_congr_left fun m hm ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, hroot m (List.mem_range.mp hm)]
  -- the sponge's values
  have eS : (SP.spS os lk).claims.map (·.2) = ([o.sp.cout] ++ o.sp.v ++ o.link.vals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l ↦ os.2.1.getD l 0) = os.2.1 := by
      have hl : os.2.1.length = 25 := by rw [← hv, List.length_map, hsh.spV]
      have := QC.map_range_getD id os.2.1 0
      rw [hl] at this
      simpa using this
    have hv4 : [lk.2.2.getD 0 0, lk.2.2.getD 1 0, lk.2.2.getD 2 0, lk.2.2.getD 3 0] = lk.2.2 :=
      four_getD _ _ (by rw [← hvals, List.length_map, hsh.vals])
    simp only [SP.spS, SP.cOut, SP.cTied, SP.cY, SP.cIn, SP.cM, SP.cX, Function.comp_def, List.map_cons,
      List.map_append, List.map_map, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [hv25, hv4, ← hcs, ← hv, ← hvals]
  -- the typed values
  have eY : (Ty.claimsOnStack (tyClaims Ti M o)).map (·.2) = [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z,
      o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z].map (ev2 M) := by
    simp only [tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil,
      List.map_append, List.cons_append, List.nil_append, gE]
    rfl
  rw [eVS]
  simp only [stackedOf, List.map_cons, List.map_append, eT, eS, eY, List.append_assoc, List.singleton_append,
    List.cons_append, List.map_nil, List.nil_append, ← h0]


end Lvm6.Node.Fin

namespace Lvm6.Node.Split

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V Lvm6.QK

/-! ## CC's lanes at `inpDH` -/

/-- **`inpDH`'s lanes are the H(0) simulation's, as one Boolean** (`ccLanesB` at H(0); proof helper): the ring
lane, claim 0's point and value cells, and the opening's level lanes `aOH j = inpDH.aL j` (`j ≤ jF`). -/
def ccLanesBH : Bool :=
  (Dep.inpDH.aRing == aRingH) &&
    decide (Dep.inpDH.z0 = (List.range P17.M).map (QC.ansAt (partLaneH (P17.commitPart.take iOodG)))) &&
    decide (Dep.inpDH.y0 = [ld2 (partLaneH (P17.commitPart.take iY0))]) &&
    (List.range (jF + 1)).all (fun j ↦ aOH j == Dep.inpDH.aL j)

/-- The one kernel evaluation. -/
theorem ccLanesBH_true : ccLanesBH = true := by decide +kernel

theorem ccLanesBH_spec : Dep.inpDH.aRing = aRingH ∧
    Dep.inpDH.z0 = (List.range P17.M).map (QC.ansAt (partLaneH (P17.commitPart.take iOodG))) ∧
    Dep.inpDH.y0 = [ld2 (partLaneH (P17.commitPart.take iY0))] ∧
      ∀ j < jF + 1, SplitAt.aOAt P17.treePartH j = Dep.inpDH.aL j := by
  have h := ccLanesBH_true
  simp only [ccLanesBH, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **The H(0) opening's slots are CC's level layouts at `inpDH`** (`layO_eq` at H(0)). -/
theorem layO_eqH : layOH =
    (QC.layRounds (P17.lvl 0).gFold 5 (Dep.inpDH.aL 0) ++ QC.layTail 5 16 12 74 (P17.lvl 0) (QC.wdOf 0)
        Whir.mid0.ht Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (Dep.inpDH.aL 0 + 27 * 5)) ++
    ((QC.layRounds (P17.lvl 1).gFold 4 (Dep.inpDH.aL 1) ++ QC.layTail 4 12 6 45 (P17.lvl 1) (QC.wdOf 1)
        Whir.mid1.ht Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (Dep.inpDH.aL 1 + 27 * 4)) ++
    QC.layFin 516 4 29 9 (P17.lvl 2) 32 9 16 2 4 (Dep.inpDH.aL 2)) := by
  rw [layOH, SplitAt.layOAt, MidP.lay_of _ midIs0, MidP.lay_of _ midIs1,
    FinP.lay_of _ finIs, ccLanesBH_spec.2.2.2 0 (by decide), ccLanesBH_spec.2.2.2 1 (by decide),
    ccLanesBH_spec.2.2.2 jF (by decide)]
  rfl

end Lvm6.Node.Split

namespace Lvm6.Node.SplitAt

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

/-! ## Claim 0 at the cells, generic in the tree part -/

section Z

variable {tp : List V.Item} (hok : walkOK (lvOf P17) (itsAt tp) = true)
  (hS : streamOkL6 (planAt tp) = true)
  {ws : List Word} (hw : hashedLen6 (planAt tp) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planAt tp) ws)

set_option hygiene false in
local notation "τA" => decode6 (planAt tp) ws
set_option hygiene false in
local notation "πA" => reassemble6 (planAt tp) (decode6 (planAt tp) ws)

include hok hS hw hM hpow in
/-- **Claim 0 is the commitment part's cells** (`Split.claim0At` at a tree part `tp`): the point of every claim the
commitment returns on its segment is the answers' cells at the ground group's lane, its value the `E 1` cell. -/
theorem claim0Cells : ∀ c0, afterV (commit6 P17) (segC tp ws) = some (.ret c0) →
    (∀ X, eqPt (((List.range P17.M).map (QC.ansAt (partLaneAt tp (P17.commitPart.take iOodG)))).map (ev2 M)) X =
      c0.1 X) ∧ [c0.2] = [ld2 (partLaneAt tp (P17.commitPart.take iY0))].map (ev2 M) := by
  intro c0 hc
  -- the commitment segment by parts
  have t1 : nxt πA P17.levs τA [.cap 0] (stAt tp ws []) = stAt tp ws [.cap 0] :=
    (stAt_append tp ws [] [.cap 0]).symm
  have t2 : nxt πA P17.levs τA [.B] (stAt tp ws [.cap 0]) = stAt tp ws [.cap 0, .B] :=
    (stAt_append tp ws [.cap 0] [.B]).symm
  have t3 : nxt πA P17.levs τA [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt tp ws [.cap 0, .B]) =
      stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] :=
    (stAt_append tp ws [.cap 0, .B] [.G (P17.lvl 0).gOod, .D (P17.M - 1)]).symm
  have eS : segC tp ws = segV πA P17.levs τA [.cap 0] (stAt tp ws []) ++
      (segV πA P17.levs τA [.B] (stAt tp ws [.cap 0]) ++
        (segV πA P17.levs τA [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt tp ws [.cap 0, .B]) ++
          segV πA P17.levs τA [.E 1] (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]))) := by
    rw [show segC tp ws = segV πA P17.levs τA ([.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++
      [.E 1]))) (stAt tp ws []) by rw [segC, segAt, commitPart_eq]; rfl]
    rw [segV_append, segV_append, segV_append, t1, t2, t3]
  have v3 : segV πA P17.levs τA [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt tp ws [.cap 0, .B]) =
      [V.NV.val πA (.rd (stAt tp ws [.cap 0, .B]).1.off 8),
        V.NV.val πA (.draw (aOf τA (stAt tp ws [.cap 0, .B]).2))] ++
        (List.range (P17.M - 1)).map
          (fun j ↦ V.NV.val πA (.draw (aOf τA ((stAt tp ws [.cap 0, .B]).2 + 1 + j)))) := by
    rw [segV_cons, (item_G πA P17.levs τA _ (stAt tp ws [.cap 0, .B])).1, (item_D πA P17.levs τA _ _).1,
      (item_G πA P17.levs τA _ (stAt tp ws [.cap 0, .B])).2.2]
  have v4 : segV πA P17.levs τA [.E 1] (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]) =
      [V.NV.val πA (.rd (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16)] := by
    rw [(item_E πA P17.levs τA 1 (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])).1]
    rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πA (.rd (stAt tp ws [.cap 0, .B]).1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πA
      (.rd (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16) = .e e := ⟨_, rfl⟩
  -- the ground draw's grind (as `hc6`)
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod
      (Lvm.FS.chalOf (aOf τA (stAt tp ws [.cap 0, .B]).2)) := by
    have h0 := inv0 hok hw
    have es : schedAt tp = P17.commitPart ++ (tp ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) := by
      simp only [schedAt, List.append_assoc]
    rw [es, its17, List.flatMap_append, commitPart_eq] at h0
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
    obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
    obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs hS hw hM i1
    rw [walk_G_append] at hdrop
    change (planAt tp).drop _ = _ at hdrop
    obtain ⟨hn, hg⟩ := getD_of_drop hdrop
    have hpo := powOK6_of_lanes hS hw hpow _ hn _ _ (by rw [hg])
    rw [show stAt tp ws [.cap 0, .B] = nxt πA P17.levs τA [.B] (nxt πA P17.levs τA [.cap 0] (st0 tp ws)) from
      nxt_cons πA P17.levs τA (.cap 0) [.B] (st0 tp ws), h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  -- the claim
  have hret := commit_ret P17 (Lvm.FS.chalOf (aOf τA (stAt tp ws [.cap 0]).2)) n'
    (Lvm.FS.chalOf (aOf τA (stAt tp ws [.cap 0, .B]).2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τA ((stAt tp ws [.cap 0, .B]).2 + 1 + j))) hp
  have eL : segC tp ws = [.cap (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τA (stAt tp ws [.cap 0]).2))] ++
        ([.e n', .c (Lvm.FS.chalOf (aOf τA (stAt tp ws [.cap 0, .B]).2))] ++
        (((List.range (P17.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τA ((stAt tp ws [.cap 0, .B]).2 + 1 + j))).map
          V.Val.c ++ [.e y']))) := by
    rw [eS, (item_cap πA P17.levs τA 0 _).1, (item_B πA P17.levs τA _).1, v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [eL, hret] at hc
  obtain rfl : _ = c0 := VerifierProgram.ret.inj (Option.some.inj hc)
  -- the simulation's events
  have h0' : Inv (planAt tp) ws (lvOf P17) w06 (st0 tp ws) (itOfs (lvOf P17) (.cap 0) ++ (its17 [.B] ++
      (its17 [.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ (its17 [.E 1] ++ its17 (tp ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))))))) := by
    have h0 := inv0 hok hw
    have es : schedAt tp = [.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ ([.E 1] ++
        (tp ++ (P17.spongePart ++ ((P17.subT.typed ++ P17.subT.bus) ++
          (P17.ringPart ++ P17.openPart))))))) := by
      rw [show schedAt tp = P17.commitPart ++ (tp ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) by
          simp only [schedAt, List.append_assoc], commitPart_eq]
      rfl
    rw [es] at h0
    simpa only [its17, List.flatMap_append, List.flatMap_singleton] using h0
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0'
  have a1 : AtPre [.cap 0] (walk (lvOf P17) w06 ([V.Item.cap 0].flatMap (itOfs (lvOf P17)))).2 := by
    refine ⟨?_, ?_⟩
    · rw [hi1, queriesOf_cons P17.levs (.cap 0)]
      rfl
    · rw [hp1, lv0]
      show (0 + 32 * 2 ^ (P17.levs.getD 0 default).lv) / 8 = 0 + 4 * 2 ^ (P17.levs.getD 0 default).lv
      omega
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_part hS hw hM hpow (pre := [.cap 0]) (part := [.B])
    (by intro it h; simp only [List.mem_singleton] at h; subst h; rfl) i1 a1
  obtain ⟨w3, i3, a3, eGD, -, -⟩ := sim_part hS hw hM hpow (pre := [.cap 0] ++ [.B])
    (part := [.G (P17.lvl 0).gOod, .D (P17.M - 1)])
    (by intro it h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    i2 a2
  clear i1 a1 i2 a2 h0' hi1 hp1
  have i3' : Inv (planAt tp) ws (lvOf P17) w3 (stAt tp ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])
      (its17 [.E 1] ++ its17 (tp ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart))))) := i3
  have a3' : AtPre [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] w3 := a3
  clear i3 a3
  have hE := sim_part hS hw hM hpow (part := [.E 1]) (fun it h ↦ by rw [List.mem_singleton.mp h]; rfl) i3' a3'
  obtain ⟨_, _, _, eE, _, _⟩ := hE
  have hl2 : P17.commitPart.take iOodG = [.cap 0, .B] := by rw [commitPart_eq]; rfl
  have hl4 : P17.commitPart.take iY0 = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] := by
    rw [commitPart_eq]; rfl
  have eGD' := eGD
  have eE' := eE
  simp only [segAt, List.singleton_append, List.cons_append, List.nil_append] at eGD' eE'
  rw [v3, hn'] at eGD'
  rw [v4, hy'] at eE'
  simp only [layItems, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD' eE'
  obtain ⟨-, hx0, hD⟩ := eGD'
  have hD' := forall₂_map_map_of hD
  obtain ⟨hy0, -⟩ := eE'
  refine ⟨fun X ↦ ?_, ?_⟩
  · refine congrArg (fun z ↦ eqPt z X) ?_
    rw [hl2, show List.range P17.M = List.range ((P17.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons,
      List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj ↦ ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 M (ld2 (partLaneAt tp [.cap 0, .B] + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD' j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 M (ld2 (partLaneAt tp [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])) :=
      hy0
    show [e2OfE y'] = [ld2 (partLaneAt tp (P17.commitPart.take iY0))].map (ev2 M)
    rw [hl4, List.map_cons, List.map_nil, hy0']

end Z

end Lvm6.Node.SplitAt

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open Lvm.QLink (laneK)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V

/-- **Claim 0 at H(0) is `inpDH`'s `z₀` and `y₀` cells** (`claim0At` at H(0); `Claim0At`'s two fields at
`inpDH`). -/
theorem claim0AtH {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws) :
    ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      (∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X) ∧ [c0.2] = Dep.inpDH.y0.map (ev2 M) := by
  intro c0 hc
  rw [planOfH_eq] at hw hpow
  rw [ccLanesBH_spec.2.1, ccLanesBH_spec.2.2.1]
  exact SplitAt.claim0Cells walkOK_H streamOk_H hw hM hpow c0 hc

end Lvm6.Node.Fin
