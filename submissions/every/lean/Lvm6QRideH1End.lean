/-
  Wave 1A LoopIR `Q` rider-end and segment-runner gadgets (`Lvm6.RideH1.Q`).

  Defines `RSt1C` (cell mirror of `RSt1`), `startValG`, `endProg1G` (all 8 riders reusing
  `Lvm6QKLayKit`, `Lvm6QKMid`, `Lvm6QKLink`, `Lvm6QKEndFrob6H`, `Lvm6QDTy`, `Lvm6QDWire`),
  and `runSegsG` with complete `HsA` + `Runs` HAR theorems (`endProg1G_har`, `runSegsG_har`).
-/
import Lvm6RideH1Prog
import Lvm6QKLay
import Lvm6QKMid
import Lvm6QKLink
import Lvm6QDCompose
import Lvm6QKEndFrob6H

set_option autoImplicit false

namespace Lvm6.RideH1.Q

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6 Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.QK Lvm6.QK.En.Frob6 Lvm6.QD Lvm6.RideH1
open Finset

/-! ## Static length/weight state tracker for `RSt1C` -/

/-- Static schedule tracker for `RSt1C`: held-point lengths and whether `spCl` is `.lt` (`spLt = true`)
or `.first` (`spLt = false`), plus whether `zc` has finished (`zcDone = true`). -/
structure QProg where
  spOut : ℕ := 0
  spL0 : ℕ := 0
  spL1 : ℕ := 0
  spL2 : ℕ := 0
  spEnd : ℕ := 0
  link : ℕ := 0
  zc : ℕ := 0
  wire : ℕ := 0
  spLt : Bool := false
  zcDone : Bool := false
  deriving DecidableEq

def QProg.get (p : QProg) : Rider1 → ℕ
  | .spOut => p.spOut
  | .spL0 => p.spL0
  | .spL1 => p.spL1
  | .spL2 => p.spL2
  | .spEnd => p.spEnd
  | .link => p.link
  | .zc => p.zc
  | .wire => p.wire

def QProg.set (p : QProg) (r : Rider1) (v : ℕ) : QProg :=
  match r with
  | .spOut => { p with spOut := v }
  | .spL0 => { p with spL0 := v }
  | .spL1 => { p with spL1 := v }
  | .spL2 => { p with spL2 := v }
  | .spEnd => { p with spEnd := v }
  | .link => { p with link := v }
  | .zc => { p with zc := v }
  | .wire => { p with wire := v }

theorem QProg.get_set (p : QProg) (r r' : Rider1) (v : ℕ) :
    (p.set r v).get r' = if r' = r then v else p.get r' := by
  cases r <;> cases r' <;> rfl

theorem QProg.spLt_set (p : QProg) (r : Rider1) (v : ℕ) :
    (p.set r v).spLt = p.spLt := by
  cases r <;> rfl

theorem QProg.zcDone_set (p : QProg) (r : Rider1) (v : ℕ) :
    (p.set r v).zcDone = p.zcDone := by
  cases r <;> rfl

def QProg.afterEnd (p : QProg) : Rider1 → Option QProg
  | .spL0 | .spL1 | .spL2 => some { p with spLt := true }
  | .spEnd => if p.spLt then some p else none
  | .zc => some { p with zcDone := true }
  | .wire => if p.zcDone then some p else none
  | _ => some p

def QProg.steps (p : QProg) : List Seg → Option QProg
  | [] => some p
  | .plain _ :: rest => p.steps rest
  | .ride r k₀ m false :: rest =>
    if k₀ = 0 ∨ p.get r = k₀ then (p.set r (k₀ + m)).steps rest else none
  | .ride r k₀ m true :: rest =>
    if (k₀ = 0 ∨ p.get r = k₀) ∧ k₀ + m = r.len then
      (p.afterEnd r).bind fun p' ↦ p'.steps rest
    else none

def QProg.afterLayers (p : QProg) : List ℕ → Option QProg
  | [] => some p
  | L :: Ls =>
    (p.steps (zPlan L)).bind fun p1 ↦
    (p1.steps (sPlan L)).bind fun p2 ↦
    p2.afterLayers Ls

theorem w1a_qProg_ok :
    ((({} : QProg).steps l0Plan).bind fun p0 ↦ p0.afterLayers (List.range' 1 23)).isSome = true := by
  decide

/-! ## Cell state `RSt1C`, shape, and representation -/

/-- Cell mirror of `RSt1` in LoopIR `BM`. -/
structure RSt1C where
  τ : List C2 := []
  spR : List C2 := []
  spV : List C2 := []
  spSl : List C2 := []
  spLanes : List C2 := []
  spCst : C2 := default
  kchal : List C2 := []
  heldVal : Rider1 → C2 := fun _ ↦ default
  heldPt : Rider1 → List C2 := fun _ ↦ []
  spCl : ClaimC := ⟨default, [], [], .first []⟩
  spOmPt : List C2 := []
  spCout : C2 := default
  spFrob : EndFrobC := ⟨[], [], [], default⟩
  lkPt : List C2 := []
  lkVals : List C2 := []
  rx : List C2 := []
  abc : List C2 := []
  γ : C2 := default
  ry : List C2 := []
  vs : List C2 := []
  rv : List C2 := []

def RSt1C.setHeld (st : RSt1C) (r : Rider1) (v : C2) (pt : List C2) : RSt1C :=
  { st with
    heldVal := fun r' ↦ if r' = r then v else st.heldVal r'
    heldPt := fun r' ↦ if r' = r then pt else st.heldPt r' }

/-- Shape invariants on `RSt1C` at schedule point `p`. -/
structure RSt1Shape (p : QProg) (st : RSt1C) : Prop where
  hτ : st.τ.length = 20
  hspR : st.spR.length = 12
  hspV : st.spV.length = 25
  hspSl : st.spSl.length = 8
  hkc : st.kchal.length = 17
  hspPt : st.spCl.point.length = 15
  hspW : match st.spCl.w with
    | .first rl => p.spLt = false ∧ rl.length = 5
    | .lt pos _ => pos.length = 11
  hHeld : ∀ r, (st.heldPt r).length = p.get r
  hZc : p.zcDone = true → st.rx.length = 20 ∧ st.abc.length = 3

/-- Memory representation `RSt1Rep M stC st`. -/
structure RSt1Rep (M : Mem) (sc : RSt1C) (st : RSt1) : Prop where
  hτ : sc.τ.map (ev2 M) = st.τ
  hspR : sc.spR.map (ev2 M) = st.spR
  hspV : sc.spV.map (ev2 M) = st.spV
  hspSl : sc.spSl.map (ev2 M) = st.spSl
  hspLanes : sc.spLanes.map (ev2 M) = eqKernelF (st.spSl.drop 3)
  hspCst : ev2 M sc.spCst = st.spCst
  hkc : sc.kchal.map (ev2 M) = st.kchal
  hHeldV : ∀ r, ev2 M (sc.heldVal r) = st.heldVal r
  hHeldP : ∀ r, (sc.heldPt r).map (ev2 M) = st.heldPt r
  hspCl : ClaimRep M sc.spCl st.spCl
  hspOmPt : sc.spOmPt.map (ev2 M) = st.spOmPt
  hspCout : ev2 M sc.spCout = st.spCout
  hspFrob : sc.spFrob.pt.map (ev2 M) = st.spFrob.pt ∧
    sc.spFrob.om.map (ev2 M) = st.spFrob.om ∧ ev2 M sc.spFrob.v = st.spFrob.v
  hlkPt : sc.lkPt.map (ev2 M) = st.lkPt
  hlkVals : sc.lkVals.map (ev2 M) = st.lkVals
  hrx : sc.rx.map (ev2 M) = st.rx
  habc : sc.abc.map (ev2 M) = st.abc
  hγ : ev2 M sc.γ = st.γ
  hry : sc.ry.map (ev2 M) = st.ry
  hvs : sc.vs.map (ev2 M) = st.vs
  hrv : sc.rv.map (ev2 M) = st.rv

def startPtC (st : RSt1C) (r : Rider1) (k₀ : ℕ) : List C2 :=
  if k₀ > 0 then st.heldPt r else []

theorem startPtC_rep {M : Mem} {sc : RSt1C} {st : RSt1} (hr : RSt1Rep M sc st) (r : Rider1) (k₀ : ℕ) :
    (startPtC sc r k₀).map (ev2 M) = startPt st r k₀ := by
  unfold startPtC startPt
  split_ifs
  · exact hr.hHeldP r
  · rfl

theorem startPtC_len {p : QProg} {sc : RSt1C} (hs : RSt1Shape p sc) {r : Rider1} {k₀ : ℕ}
    (hk : k₀ = 0 ∨ p.get r = k₀) : (startPtC sc r k₀).length = k₀ := by
  unfold startPtC
  split_ifs with h
  · rcases hk with rfl | heq
    · omega
    · rw [hs.hHeld r, heq]
  · simp; omega

/-! ## Small `eqPre` / `iota` / `dot` helpers in `BM` -/

section Helpers

variable {c : Ctx} {M : Mem}

private theorem hs_sc2_len (R q : ℕ) (claim : C2) : Hs c M (sc2 R q claim) fun o ↦ o.1.length = R :=
  hs_mono (hs_sc2 R q claim) fun o h ↦ by rw [h.1]; simp [sc2Ans]

private theorem eqEvalF_eq_eqPre : ∀ (a b : List E2), a.length = b.length → eqEvalF a b = eqPre a b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    simp only [eqEvalF, List.zipWith_cons_cons, List.foldl_cons, eqPre, one_mul]
    rw [← eqEvalF_eq_eqPre xs ys h']
    simp only [eqEvalF]
    clear h h'
    generalize List.zipWith (fun x z ↦ 1 + x + z) xs ys = l
    have hfold : ∀ (s : E2) (l : List E2), l.foldl (· * ·) s = s * l.foldl (· * ·) 1 := by
      intro s l
      induction l generalizing s with
      | nil => simp
      | cons a as ih =>
        simp only [List.foldl_cons, one_mul]
        rw [ih (s * a), ih a, mul_assoc]
    exact hfold (1 + x + y) l

private theorem hs_eqPreG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    (a b : List C2) (hl : a.length = b.length) :
    Hs c M (g2EqEval z one a b) fun r ↦ ev2 M r = eqPre (a.map (ev2 M)) (b.map (ev2 M)) := by
  refine hs_mono (hs_g2EqEval hz one a b hl) fun r hr ↦ ?_
  rw [ev2, hr, hone, one_mul, Lvm6.QK.toE2_eqEvalF, ← Lvm6.QD.map_ev2, ← Lvm6.QD.map_ev2]
  exact eqEvalF_eq_eqPre _ _ (by simp [hl])

/-- Compute `startVal` of rider `r` at offset `k₀` in `BM`. -/
def startValG (z one : C2) (st : RSt1C) (r : Rider1) (k₀ : ℕ) : BM C2 :=
  if k₀ > 0 then pure (st.heldVal r)
  else match r with
    | .spOut => pure st.spCst
    | .spL0 | .spL1 | .spL2 =>
      let step := match r with | .spL0 => 0 | .spL1 => 1 | _ => 2
      (match st.spCl.w with
        | .first rl => g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B
        | .lt pos β =>
          g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
          g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A) >>= fun fs ↦
      iotaMultiG z one 12 step st.spCl.point fs >>= fun iota ↦
      g2Add st.spCl.value iota
    | .spEnd => pure st.spCl.value
    | .link => pure z
    | .zc => pure z
    | .wire =>
      let a0 := st.abc.getD 0 z
      let a1 := st.abc.getD 1 z
      let a2 := st.abc.getD 2 z
      g2Mul st.γ a2 a1 >>= fun t1 ↦ g2Mul st.γ t1 a0

private theorem hs_spFs {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    {p : QProg} {sc : RSt1C} (hs : RSt1Shape p sc) :
    Hs c M (match sc.spCl.w with
        | .first rl => g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B
        | .lt pos β =>
          g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
          g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A)
      (fun fs ↦ fs.map (ev2 M) = (List.range 7).map fun i ↦ (wOf M sc.spCl.w).getD (Lvm.Q1.iotaPos i) 0) := by
  have hspW := hs.hspW
  cases hw : sc.spCl.w with
  | first rl =>
    refine hs_bind (hs_tab hz hone rl) fun B hB ↦
      hs_mono (hs_firstIotaG hz B _ hB) fun fs hfs ↦ ?_
    rw [hfs, wOf, firstW_eq]
  | lt pos β =>
    rw [hw] at hspW
    refine hs_bind (hs_tab hz hone (pos.drop 6)) fun eL heL ↦
      hs_bind (hs_laneWG hz β pos eL heL) fun B hB ↦
      hs_bind (hs_tab hz hone (pos.take 6)) fun A hA ↦
      hs_mono (hs_ltIotaG hz B _ hB A _ hA) fun fs hfs ↦ ?_
    rw [hfs, wOf, batchW_eq (p := pos.map (ev2 M)) (by rw [List.length_map, hspW]), List.map_take]

private theorem claim_eq_of_rep {sc : ClaimC} {cl : KClaim E2} (h : ClaimRep M sc cl) :
    (⟨ev2 M sc.value, sc.mu.map (ev2 M), sc.point.map (ev2 M), wOf M sc.w⟩ : KClaim E2) = cl := by
  obtain ⟨hv, hmu, hpt, hw⟩ := h
  cases cl
  simp only at hv hmu hpt hw
  rw [hv, hmu, hpt, hw]

theorem hs_startValG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    {p : QProg} {sc : RSt1C} (hs : RSt1Shape p sc)
    (r : Rider1) (k₀ : ℕ) (hzc : r = .wire → k₀ = 0 → p.zcDone = true) :
    Hs c M (startValG z one sc r k₀) fun v ↦ ∀ st : RSt1, RSt1Rep M sc st → ev2 M v = startVal st r k₀ := by
  unfold startValG
  split_ifs with hk
  · exact hs_pure fun st hrep ↦ by unfold startVal; rw [ite_eq_left hk]; exact hrep.hHeldV r
  · have hz' := ev2_zero hz
    let clC : KClaim E2 := ⟨ev2 M sc.spCl.value, sc.spCl.mu.map (ev2 M), sc.spCl.point.map (ev2 M), wOf M sc.spCl.w⟩
    cases r with
    | spOut =>
      exact hs_pure fun st hrep ↦ by unfold startVal; rw [ite_eq_right hk]; exact hrep.hspCst
    | spL0 =>
      refine hs_bind (hs_spFs hz hone hs) fun fs hfs ↦
        hs_bind (hs_iotaMultiG hz hone 12 0 (by omega) sc.spCl.point fs clC rfl hfs) fun iota hiota ↦
        hs_mono (hs2_add sc.spCl.value iota) fun v hv st hrep ↦ ?_
      change ev2 M v = if k₀ > 0 then st.heldVal .spL0 else st.spCl.value + iotaSB 12 0 st.spCl
      rw [ite_eq_right hk, hv, hrep.hspCl.1, hiota]; dsimp only [clC]; rw [claim_eq_of_rep hrep.hspCl]
    | spL1 =>
      refine hs_bind (hs_spFs hz hone hs) fun fs hfs ↦
        hs_bind (hs_iotaMultiG hz hone 12 1 (by omega) sc.spCl.point fs clC rfl hfs) fun iota hiota ↦
        hs_mono (hs2_add sc.spCl.value iota) fun v hv st hrep ↦ ?_
      change ev2 M v = if k₀ > 0 then st.heldVal .spL1 else st.spCl.value + iotaSB 12 1 st.spCl
      rw [ite_eq_right hk, hv, hrep.hspCl.1, hiota]; dsimp only [clC]; rw [claim_eq_of_rep hrep.hspCl]
    | spL2 =>
      refine hs_bind (hs_spFs hz hone hs) fun fs hfs ↦
        hs_bind (hs_iotaMultiG hz hone 12 2 (by omega) sc.spCl.point fs clC rfl hfs) fun iota hiota ↦
        hs_mono (hs2_add sc.spCl.value iota) fun v hv st hrep ↦ ?_
      change ev2 M v = if k₀ > 0 then st.heldVal .spL2 else st.spCl.value + iotaSB 12 2 st.spCl
      rw [ite_eq_right hk, hv, hrep.hspCl.1, hiota]; dsimp only [clC]; rw [claim_eq_of_rep hrep.hspCl]
    | spEnd =>
      exact hs_pure fun st hrep ↦ by unfold startVal; rw [ite_eq_right hk]; exact hrep.hspCl.1
    | link =>
      exact hs_pure fun _ _ ↦ by unfold startVal; rw [ite_eq_right hk]; exact hz'
    | zc =>
      exact hs_pure fun _ _ ↦ by unfold startVal; rw [ite_eq_right hk]; exact hz'
    | wire =>
      have hk0 : k₀ = 0 := by omega
      have _ := (hs.hZc (hzc rfl hk0)).2
      refine hs_bind (hs2_mul _ _ _) fun t1 ht1 ↦ hs_mono (hs2_mul _ _ _) fun v hv st hrep ↦ ?_
      unfold startVal; rw [ite_eq_right hk]
      rw [hv, ht1, hrep.hγ, ev2_getDz hrep.habc hz', ev2_getDz hrep.habc hz', ev2_getDz hrep.habc hz']
      unfold Ty.wBatchE; ring

/-! ## `endProg1G` for all 8 riders -/

/-- LoopIR `Q` gadget for `endProg1` at stream lane `q`, returning `(endF, updatedState)`. -/
def endProg1G (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (z one : C2) (r : Rider1) (q : ℕ) (pt : List C2) (st : RSt1C) (gate : Cell) :
    BM (C2 × RSt1C) :=
  match r with
  | .spOut =>
    let cout := ld2 q
    g2EqTab z [one] pt >>= fun tab ↦
    g2EqTab z [one] (st.spSl.take 3) >>= fun segs ↦
    mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) z, st.spLanes.getD l z))) (List.range 7) >>= fun ms ↦
    g2Dot z ((List.range 7).map fun m ↦ (segs.getD m z, ms.getD m z)) >>= fun mw ↦
    g2Mul mw cout z >>= fun endF ↦
    pure (endF, { st with spOmPt := pt, spCout := cout })
  | .spL0 | .spL1 | .spL2 =>
    let t0 := ld2 q
    let t1 := ld2 (q + 2)
    let t2 := ld2 (q + 4)
    let beta := ld2 (q + 7)
    let pRow := pt.take 15
    let pPos := pt.drop 15
    g2EqEval z one st.spCl.point pRow >>= fun ep ↦
    (match st.spCl.w with
      | .first rl => g2EqTab z [one] rl >>= fun B ↦ firstDotG z one B pPos
      | .lt pos β =>
        g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
        ltDotG z one B (pos.take 6) pPos) >>= fun wDot ↦
    g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun chi ↦
    g2Mul ep wDot z >>= fun ew ↦ g2Mul ew chi z >>= fun endF ↦
    g2Mul beta t2 t1 >>= fun tt ↦ g2Mul beta tt t0 >>= fun vNxt ↦
    pure (endF, { st with spCl := ⟨vNxt, [], pRow, .lt pPos beta⟩ })
  | .spEnd =>
    let vSp := ld2 q
    match st.spCl.w with
    | .lt pos β =>
      spEndRideFrobG 12 st.spCl pos β pt vSp >>= fun bc ↦
      pure (vSp, { st with spFrob := { bc with pt := bc.pt ++ [z, one] } })
    | .first _ =>
      g2Assert one gate >>= fun _ ↦ pure (vSp, st)
  | .link =>
    let vals := (List.range 4).map fun k ↦ ld2 (q + 2 * k)
    let rho := st.kchal.take 12
    g2PreRec z rho pt (B - 1) (z, z, one) >>= fun p1 ↦
    g2PreRec z rho pt (K₁ + 31) (z, z, one) >>= fun p2 ↦
    g2PreRec z rho pt K₁ (z, z, one) >>= fun p3 ↦
    g2PreRec z rho pt (K₂ + 31) (z, z, one) >>= fun p4 ↦
    g2PreRec z rho pt K₂ (z, z, one) >>= fun p5 ↦
    g2Add p1.1 p2.1 >>= fun s12 ↦ g2Add s12 p3.1 >>= fun s3 ↦ g2Add s3 p4.1 >>= fun s4 ↦
    g2Add s4 p5.1 >>= fun cs ↦
    g2EqEval z one rho pt >>= fun ee ↦
    g2Prod z one (pt.drop 10) >>= fun sel ↦
    g2Add (vals.getD 1 z) (vals.getD 2 z) >>= fun im ↦
    g2Mul sel (vals.getD 3 z) im >>= fun inner ↦
    g2Mul ee inner z >>= fun t1 ↦
    g2Mul cs (vals.getD 0 z) t1 >>= fun endF ↦
    pure (endF, { st with lkPt := pt, lkVals := vals })
  | .zc =>
    let v0 := ld2 q
    let v1 := ld2 (q + 2)
    let v2 := ld2 (q + 4)
    let γ := ld2 (q + 7)
    g2EqEval z one st.τ pt >>= fun ep ↦
    g2Mul v0 v1 v2 >>= fun ab ↦
    g2Mul ep ab z >>= fun endF ↦
    pure (endF, { st with rx := pt, abc := [v0, v1, v2], γ := γ })
  | .wire =>
    let vs := (List.range 4).map fun i ↦ ld2 (q + 2 * i)
    let rv := (List.range 4).map fun i ↦ ld2 (q + 8 + 2 * i)
    qacc6 Ti.Q Ti.lay ain yIn (st.rx ++ pt) vs own ownY (q + 16) gate >>= fun _ ↦
    g2Mul st.γ st.γ z >>= fun γ2 ↦
    g2Add (vs.getD 2 z) (vs.getD 3 z) >>= fun v23 ↦
    g2Mul st.γ (vs.getD 1 z) (vs.getD 0 z) >>= fun w01 ↦
    g2Mul γ2 v23 w01 >>= fun wG ↦
    g2Sum z rv >>= fun sRv ↦
    g2Sel z one (pt.drop 10) (pubBase Ti / 2 ^ 10) >>= fun sel ↦
    pubDot6 z one (pt.take 10) (fun j ↦ pubC (pubBase Ti + j)) >>= fun pd ↦
    g2Mul sel pd z >>= fun pv ↦
    onesSum6 z one pt (onesOf Ti) >>= fun ov ↦
    g2Add pv ov >>= fun vt ↦
    g2Add sRv vt >>= fun rhs ↦
    g2Mul wG rhs z >>= fun endF ↦
    pure (endF, { st with ry := pt, vs := vs, rv := rv })

/-- HAR of `endProg1G` for every rider `r : Rider1` (universally quantified over represented `st`). -/
theorem endProg1G_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    {p p' : QProg} {sc : RSt1C} (hs : RSt1Shape p sc)
    (r : Rider1) (hEnd : p.afterEnd r = some p') (q : ℕ) (pt : List C2) (hpt : pt.length = r.len)
    (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (endProg1G Ti pubC ain yIn own ownY B K₁ K₂ z one r q pt sc gate) fun er ↦
      RSt1Shape p' er.2 ∧
      (r = .wire → accOut6 (ain.map (ev2 M), ev2 M yIn) (Lvm6.QK.gdraws M (q + 16) 2)
          (er.2.rx.map (ev2 M) ++ er.2.ry.map (ev2 M))
          (Lvm6.QK.scal M (q + 16 + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (q + 16 + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY)) ∧
      ∀ st : RSt1, RSt1Rep M sc st →
        Runs M (layItems r.endItems q)
          (endProg1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) r (pt.map (ev2 M)) st)
          (fun erV ↦ ev2 M er.1 = erV.1 ∧ RSt1Rep M er.2 erV.2) := by
  have hz' := ev2_zero hz
  cases r with
  | spOut =>
    simp only [QProg.afterEnd, Option.some.injEq] at hEnd; subst hEnd
    unfold endProg1G
    refine hsA_bind (hsA_of_hs (hs_tab hz hone pt)) fun tab htab ↦
      hsA_bind (hsA_of_hs (hs_tab hz hone (sc.spSl.take 3))) fun segs hsegs ↦ ?_
    have hms : Hs c M (mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
        (tab.getD (25 * (m + 1) + l) z, sc.spLanes.getD l z))) (List.range 7))
        (fun ms ↦ ∀ st : RSt1, RSt1Rep M sc st →
          ms.map (ev2 M) = (List.range 7).map fun m ↦
            ∑ l ∈ range 25, eqAtF (pt.map (ev2 M)) (25 * (m + 1) + l) * eqAtF (st.spSl.drop 3) l) := by
      refine hs_mono (hsM_mapB _ (fun m ↦ ∑ l ∈ range 25,
          eqAtF (pt.map (ev2 M)) (25 * (m + 1) + l) * ev2 M (sc.spLanes.getD l z)) (List.range 7) fun m hm ↦
          hs_mono (hs2_dot z _) fun rv hrv ↦ ?_) fun ms hms' st hrep ↦ ?_
      · have hm7 : m < 7 := List.mem_range.mp hm
        rw [hrv, hz', zero_add, List.map_map, lsum_range']
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl25 : l < 25 := Finset.mem_range.mp hl
        have hidx : 25 * (m + 1) + l < 2 ^ (pt.map (ev2 M)).length := by
          rw [List.length_map, hpt]; change 25 * (m + 1) + l < 2 ^ 8; omega
        simp only [Function.comp_def]
        rw [ev2_getDz htab hz', eqKernelF_getD, ite_eq_left hidx]
      · rw [hms']
        refine List.map_congr_left fun m _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hl25 : l < 25 := Finset.mem_range.mp hl
        have hl32 : l < 2 ^ (st.spSl.drop 3).length := by
          rw [← hrep.hspSl, List.length_drop, List.length_map, hs.hspSl]; omega
        rw [ev2_getDz hrep.hspLanes hz', eqKernelF_getD, ite_eq_left hl32]
    refine hsA_bind (hsA_of_hs hms) fun ms hms' ↦
      hsA_bind (hsA_of_hs (hs2_dot z _)) fun mw hmw ↦
      hsA_bind (hsA_of_hs (hs2_mul mw (ld2 q) z)) fun endF hendF ↦ hsA_pure ?_
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, hs.hspW, hs.hHeld, hs.hZc⟩,
      fun h ↦ by simp at h, fun st hrep hpw evs hev ↦ ?_⟩
    have hmwE : ev2 M mw = midWtB (st.spSl.take 3) (st.spSl.drop 3) (pt.map (ev2 M)) := by
      rw [hmw, hz', zero_add, List.map_map, lsum_range']
      unfold midWtB
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm7 : m < 7 := Finset.mem_range.mp hm
      have h3 : (st.spSl.take 3).length = 3 := by
        rw [← hrep.hspSl, List.length_take, List.length_map, hs.hspSl]; omega
      simp only [Function.comp_def]
      rw [ev2_getDz hsegs hz', ev2_getDz (hms' st hrep) hz', List.map_take, hrep.hspSl, eqKernelF_getD,
        ite_eq_left (by rw [h3]; omega), getD_map_range _ hm7]
    unfold endProg1
    refine runs_bind (runs_e2Read' M q) (fun cout hcout ↦ runs_pure ⟨?_, ?_⟩) hpw evs hev
    · rw [hendF, hz', add_zero, hmwE, hcout]
    · exact { hrep with hspOmPt := rfl, hspCout := hcout.symm }
  | spL0 | spL1 | spL2 =>
    simp only [QProg.afterEnd, Option.some.injEq] at hEnd; subst hEnd
    unfold endProg1G
    have h15 : (pt.take 15).length = 15 := by simp [hpt, Rider1.len]
    have h11 : (pt.drop 15).length = 11 := by simp [hpt, Rider1.len]
    have hdot : Hs c M (match sc.spCl.w with
        | .first rl => g2EqTab z [one] rl >>= fun B ↦ firstDotG z one B (pt.drop 15)
        | .lt pos β =>
          g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
          ltDotG z one B (pos.take 6) (pt.drop 15))
        (fun d ↦ ∀ st : RSt1, RSt1Rep M sc st →
          ev2 M d = dotF ((eqKernelF ((pt.map (ev2 M)).drop 15)).take LeanVM.Protocol.Verifier.keccakBits)
            st.spCl.weights) := by
      have hspW := hs.hspW
      cases hw : sc.spCl.w with
      | first rl =>
        refine hs_bind (hs_tab hz hone rl) fun B hB ↦
          hs_mono (hs_firstDotG hz hone B _ hB (pt.drop 15) h11) fun d hd st hrep ↦ ?_
        have hwts := hrep.hspCl.2.2.2; rw [hw] at hwts
        rw [hd, ← hwts, wOf, firstW_eq, List.map_drop]
      | lt pos β =>
        rw [hw] at hspW
        refine hs_bind (hs_tab hz hone (pos.drop 6)) fun eL heL ↦
          hs_bind (hs_laneWG hz β pos eL heL) fun B hB ↦
          hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hspW]) (pt.drop 15) h11) fun d hd st hrep ↦ ?_
        have hwts := hrep.hspCl.2.2.2; rw [hw] at hwts
        rw [hd, ← hwts, wOf, batchW_eq (p := pos.map (ev2 M)) (by rw [List.length_map, hspW]),
          List.map_take, List.map_drop]
    refine hsA_bind (hsA_of_hs (hs_eqPreG hz hone sc.spCl.point (pt.take 15) (hs.hspPt.trans h15.symm))) fun ep hep ↦
      hsA_bind (hsA_of_hs hdot) fun wDot hwDot ↦
      hsA_bind (hsA_of_hs (hs2_one (ld2 (q + 2)))) fun t1' ht1' ↦
      hsA_bind (hsA_of_hs (hs2_mul t1' (ld2 (q + 4)) (ld2 q))) fun chi hchi ↦
      hsA_bind (hsA_of_hs (hs2_mul ep wDot z)) fun ew hew ↦
      hsA_bind (hsA_of_hs (hs2_mul ew chi z)) fun endF hendF ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 7)) (ld2 (q + 4)) (ld2 (q + 2)))) fun tt htt ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 7)) tt (ld2 q))) fun vNxt hvNxt ↦ hsA_pure ?_
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, h15, h11, hs.hHeld, hs.hZc⟩,
      fun h ↦ by simp at h, fun st hrep hpw evs hev ↦ ?_⟩
    have hlay' : layItems [.E 3, .G 2] q = layItems [.E 3] q ++ layItems [.G 2] (q + 6) := by
      rw [show ([.E 3, .G 2] : List Item) = [.E 3] ++ [.G 2] from rfl, layItems_append]; rfl
    rw [Rider1.endItems, hlay'] at hpw hev
    unfold endProg1
    refine runs_bind (runs_e2Reads' M 3 q) (fun t ht ↦
      runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) (q + 6))
        (fun beta hbeta ↦ runs_pure ⟨?_, ?_⟩)) hpw evs hev
    · subst ht hbeta
      have ht0 : (scal M q 3).getD 0 0 = ev2 M (ld2 q) := rfl
      have ht1 : (scal M q 3).getD 1 0 = ev2 M (ld2 (q + 2)) := rfl
      have ht2 : (scal M q 3).getD 2 0 = ev2 M (ld2 (q + 4)) := rfl
      rw [hendF, hz', add_zero, hew, hz', add_zero, hep, hrep.hspCl.2.2.1, List.map_take,
        hwDot st hrep, hchi, ht1', ht0, ht1, ht2]; ring
    · subst ht hbeta
      have ht0 : (scal M q 3).getD 0 0 = ev2 M (ld2 q) := rfl
      have ht1 : (scal M q 3).getD 1 0 = ev2 M (ld2 (q + 2)) := rfl
      have ht2 : (scal M q 3).getD 2 0 = ev2 M (ld2 (q + 4)) := rfl
      refine { hrep with hspCl := ⟨?_, rfl, by simp, ?_⟩ }
      · rw [hvNxt, htt, ht0, ht1, ht2]; dsimp only; rw [show q + 6 + 1 = q + 7 by omega]; ring
      · simp only [wOf, List.map_drop, show q + 6 + 1 = q + 7 by omega]
  | spEnd =>
    simp only [QProg.afterEnd] at hEnd
    split_ifs at hEnd with hlt
    simp only [Option.some.injEq] at hEnd; subst hEnd
    unfold endProg1G
    have hspW := hs.hspW
    cases hw : sc.spCl.w with
    | first rl =>
      rw [hw, hlt] at hspW; cases hspW.1
    | lt pos β =>
      rw [hw] at hspW
      refine hsA_bind (hsA_of_hs (hs_spEndRideFrobG sc.spCl pos β pt (ld2 q) hs.hspPt hpt hw hspW
        ⟨ev2 M sc.spCl.value, sc.spCl.mu.map (ev2 M), sc.spCl.point.map (ev2 M), wOf M sc.spCl.w⟩
        ⟨rfl, rfl, rfl, rfl⟩)) fun bc hbc ↦ hsA_pure ?_
      refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, hs.hspW, hs.hHeld, hs.hZc⟩,
      fun h ↦ by simp at h, fun st hrep hpw evs hev ↦ ?_⟩
      unfold endProg1
      refine runs_bind (runs_e2Read' M q) (fun vSp hvSp ↦ runs_pure ⟨hvSp.symm, ?_⟩) hpw evs hev
      refine { hrep with hspFrob := ⟨?_, ?_, hbc.2.2.2.trans hvSp.symm⟩ }
      · have h1 : ev2 M one = 1 := by simp [ev2, hone, FE2.toE2_one]
        dsimp only
        rw [List.map_append, hbc.2.1, hrep.hspCl.2.2.1]
        simp [hz', h1, bitsF, List.append_assoc]
      · dsimp only
        rw [hbc.2.2.1, hrep.hspCl.2.2.1, hrep.hspCl.2.2.2]
  | link =>
    simp only [QProg.afterEnd, Option.some.injEq] at hEnd; subst hEnd
    unfold endProg1G
    have hlr : (sc.kchal.take 12).length = 12 := by simp [hs.hkc]
    have hpt12 : pt.length = 12 := hpt
    refine hsA_bind (hsA_of_hs (hs_g2PreRec hz hone (sc.kchal.take 12) pt (B - 1))) fun p1 hp1 ↦
      hsA_bind (hsA_of_hs (hs_g2PreRec hz hone (sc.kchal.take 12) pt (K₁ + 31))) fun p2 hp2 ↦
      hsA_bind (hsA_of_hs (hs_g2PreRec hz hone (sc.kchal.take 12) pt K₁)) fun p3 hp3 ↦
      hsA_bind (hsA_of_hs (hs_g2PreRec hz hone (sc.kchal.take 12) pt (K₂ + 31))) fun p4 hp4 ↦
      hsA_bind (hsA_of_hs (hs_g2PreRec hz hone (sc.kchal.take 12) pt K₂)) fun p5 hp5 ↦ ?_
    rw [preCFF_eq _ _ _ (by rw [List.length_map, List.length_map, hlr, hpt12]) (by rw [List.length_map, hlr]; omega)] at hp1
    rw [preCFF_eq _ _ _ (by rw [List.length_map, List.length_map, hlr, hpt12]) (by rw [List.length_map, hlr]; omega)] at hp2
    rw [preCFF_eq _ _ _ (by rw [List.length_map, List.length_map, hlr, hpt12]) (by rw [List.length_map, hlr]; omega)] at hp3
    rw [preCFF_eq _ _ _ (by rw [List.length_map, List.length_map, hlr, hpt12]) (by rw [List.length_map, hlr]; omega)] at hp4
    rw [preCFF_eq _ _ _ (by rw [List.length_map, List.length_map, hlr, hpt12]) (by rw [List.length_map, hlr]; omega)] at hp5
    simp only [Prod.mk.injEq] at hp1 hp2 hp3 hp4 hp5
    refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s12 h12 ↦
      hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s3 h3 ↦
      hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s4 h4 ↦
      hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun cs hcs ↦
      hsA_bind (hsA_of_hs (hs_g2EqEval hz one _ _ (hlr.trans hpt12.symm))) fun ee hee ↦
      hsA_bind (hsA_of_hs (hs_g2Prod hz one _)) fun sel hsel ↦
      hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun im him ↦
      hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun inner hin ↦
      hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 ↦
      hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun endF hendF ↦ hsA_pure ?_
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, hs.hspW, hs.hHeld, hs.hZc⟩,
      fun h ↦ by simp at h, fun st hrep hpw evs hev ↦ ?_⟩
    unfold endProg1
    refine runs_bind (runs_e2Reads' M 4 q) (fun vals hvals ↦ runs_pure ⟨?_, ?_⟩) hpw evs hev
    · subst hvals
      have hsel' : sel.val M = selXF 10 (pt.map (C2.val M)) := by
        rw [hsel, hone, one_mul, selXF, prodF_eq, List.map_drop]
      have hv0 : ((List.range 4).map (fun k ↦ ld2 (q + 2 * k))).getD 0 z = ld2 q := rfl
      have hv1 : ((List.range 4).map (fun k ↦ ld2 (q + 2 * k))).getD 1 z = ld2 (q + 2) := rfl
      have hv2 : ((List.range 4).map (fun k ↦ ld2 (q + 2 * k))).getD 2 z = ld2 (q + 4) := rfl
      have hv3 : ((List.range 4).map (fun k ↦ ld2 (q + 2 * k))).getD 3 z = ld2 (q + 6) := rfl
      have hvalF : endF.val M =
          contShiftF (rowsBK2 B K₁ K₂) ((sc.kchal.take 12).map (C2.val M)) (pt.map (C2.val M)) * (ld2 q).val M +
          eqEvalF ((sc.kchal.take 12).map (C2.val M)) (pt.map (C2.val M)) *
            ((ld2 (q + 2)).val M + (ld2 (q + 4)).val M + selXF 10 (pt.map (C2.val M)) * (ld2 (q + 6)).val M) := by
        rw [hendF, ht1, hin, him, hsel', hee, hone, one_mul, hz, add_zero, hcs, h4, h3, h12,
          hv0, hv1, hv2, hv3, contShiftF_pre2, contShiftF_pre, ← hp1.1, ← hp2.1, ← hp3.1, ← hp4.1, ← hp5.1]
        ring
      have hs0 : (scal M q 4).getD 0 0 = ev2 M (ld2 q) := rfl
      have hs1 : (scal M q 4).getD 1 0 = ev2 M (ld2 (q + 2)) := rfl
      have hs2 : (scal M q 4).getD 2 0 = ev2 M (ld2 (q + 4)) := rfl
      have hs3 : (scal M q 4).getD 3 0 = ev2 M (ld2 (q + 6)) := rfl
      rw [ev2, hvalF, FE2.toE2_add, FE2.fe2_mul_eq, FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_add,
        FE2.fe2_mul_eq, Lvm6.QK.toE2_contShiftF, Lvm6.QK.toE2_eqEvalF, Lvm6.QK.toE2_selXF,
        ← Lvm6.QD.map_ev2, ← Lvm6.QD.map_ev2, List.map_take, hrep.hkc, hs0, hs1, hs2, hs3]
      rfl
    · refine { hrep with hlkPt := rfl, hlkVals := ?_ }
      rw [hvals]; rfl
  | zc =>
    simp only [QProg.afterEnd, Option.some.injEq] at hEnd; subst hEnd
    unfold endProg1G
    refine hsA_bind (hsA_of_hs (hs_eqPreG hz hone sc.τ pt (hs.hτ.trans hpt.symm))) fun ep hep ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 q) (ld2 (q + 2)) (ld2 (q + 4)))) fun ab hab ↦
      hsA_bind (hsA_of_hs (hs2_mul ep ab z)) fun endF hendF ↦ hsA_pure ?_
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, hs.hspW, hs.hHeld, fun _ ↦ ⟨hpt, rfl⟩⟩,
      fun h ↦ by simp at h, fun st hrep hpw evs hev ↦ ?_⟩
    have hlay' : layItems [.E 3, .G 2] q = layItems [.E 3] q ++ layItems [.G 2] (q + 6) := by
      rw [show ([.E 3, .G 2] : List Item) = [.E 3] ++ [.G 2] from rfl, layItems_append]; rfl
    rw [Rider1.endItems, hlay'] at hpw hev
    unfold endProg1
    refine runs_bind (runs_e2Reads' M 3 q) (fun v hv ↦
      runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) (q + 6))
        (fun γ hγ ↦ runs_pure ⟨?_, ?_⟩)) hpw evs hev
    · subst hv hγ
      have hv0 : (scal M q 3).getD 0 0 = ev2 M (ld2 q) := rfl
      have hv1 : (scal M q 3).getD 1 0 = ev2 M (ld2 (q + 2)) := rfl
      have hv2 : (scal M q 3).getD 2 0 = ev2 M (ld2 (q + 4)) := rfl
      rw [hendF, hz', add_zero, hep, hrep.hτ, hab, hv0, hv1, hv2]
    · subst hv hγ
      exact { hrep with hrx := rfl, habc := rfl, hγ := rfl }
  | wire =>
    simp only [QProg.afterEnd] at hEnd
    split_ifs at hEnd with hzd
    simp only [Option.some.injEq] at hEnd; subst hEnd
    have hrx20 : sc.rx.length = 20 := (hs.hZc hzd).1
    have hrxy : (sc.rx ++ pt).length = Lvm.Typed.xVars + Lvm.Typed.yVars := by
      rw [List.length_append, hrx20, hpt]; rfl
    unfold endProg1G
    refine hsA_bind (qacc6_har Ti.Q Ti.lay ain yIn (sc.rx ++ pt)
      ((List.range 4).map fun i ↦ ld2 (q + 2 * i)) own ownY hain hrxy rfl hown (q + 16) gate c M hg) fun _ hacc ↦
      hsA_bind (hsA_of_hs (hs2_mul sc.γ sc.γ z)) fun γ2 hγ2 ↦
      hsA_bind (hsA_of_hs (hs2_add _ _)) fun v23 hv23 ↦
      hsA_bind (hsA_of_hs (hs2_mul sc.γ _ _)) fun w01 hw01 ↦
      hsA_bind (hsA_of_hs (hs2_mul γ2 v23 w01)) fun wG hwG ↦
      hsA_bind (hsA_of_hs (hs2_sum z _)) fun sRv hsRv ↦
      hsA_bind (hsA_of_hs (hs_g2Sel hz hone (pt.drop 10) (pubBase Ti / 2 ^ 10))) fun sel hsel ↦
      hsA_bind (hsA_of_hs (hs_pubDot6 hz hone (pt.take 10) (by simp [hpt, Rider1.len])
        (fun j ↦ pubC (pubBase Ti + j)))) fun pd hpd ↦
      hsA_bind (hsA_of_hs (hs2_mul sel pd z)) fun pv hpv ↦
      hsA_bind (hsA_of_hs (hs_onesSum6 hz hone pt (onesOf Ti))) fun ov hov ↦
      hsA_bind (hsA_of_hs (hs2_add pv ov)) fun vt hvt ↦
      hsA_bind (hsA_of_hs (hs2_add sRv vt)) fun rhs hrhs ↦
      hsA_bind (hsA_of_hs (hs2_mul wG rhs z)) fun endF hendF ↦ hsA_pure ?_
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, hs.hspW, hs.hHeld, hs.hZc⟩,
      fun _ ↦ ?_, fun st hrep hpw evs hev ↦ ?_⟩
    · have h1 := hacc.1
      rw [List.map_append] at h1
      exact h1
    · have hlay' : layItems [.E 4, .E 4, .G 1, .G 1, .E 44, .G 6] q =
          layItems [.E 4] q ++ (layItems [.E 4] (q + 8) ++ layItems Lvm6.QD.accItems (q + 16)) := by
        have hs1 : ([.E 4, .E 4, .G 1, .G 1, .E 44, .G 6] : List Item) =
            [.E 4] ++ ([.E 4] ++ Lvm6.QD.accItems) := rfl
        rw [hs1, layItems_append, layItems_append]; rfl
      rw [Rider1.endItems, hlay'] at hpw hev
      unfold endProg1
      have haccRun : ∀ vs, vs = scal M q 4 →
          Runs M (layItems Lvm6.QD.accItems (q + 16))
            (Ty.accProgE Ti.Q Ti.lay (ev2 M yIn) (ain.map (ev2 M)) (st.rx ++ pt.map (ev2 M)) vs)
            (fun _ ↦ True) := fun vs hvs hpw' evs' hev' ↦ by
        refine ⟨(), ?_, trivial⟩
        have hr := hacc.2 hPhi hpw' evs' hev'
        rw [List.map_append, hrep.hrx] at hr
        have hvs' : (((List.range 4).map fun i ↦ ld2 (q + 2 * i)).map (ev2 M)) = scal M q 4 := by
          simp [scal, List.map_map]
        rw [hvs, ← hvs']; exact hr
      refine runs_bind (runs_e2Reads' M 4 q) (fun vs hvs ↦
        runs_bind (runs_e2Reads' M 4 (q + 8)) (fun rv hrv ↦
          runs_bind' (l₂ := []) (List.append_nil _).symm (haccRun vs hvs)
            (fun _ _ ↦ runs_pure ⟨?_, ?_⟩))) hpw evs hev
      · subst hvs hrv
        have hpdE : ev2 M pd = ∑ j ∈ range (2 ^ 10),
            E2V.eqAtF ((pt.map (ev2 M)).take 10) j * Lvm6.Mb.kG (pw (pubBase Ti + j)) := by
          rw [hpd, List.map_take]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hpub j (Finset.mem_range.mp hj)]; rfl
        have hvtE : ev2 M vt = Ty.virtE Ti pw (pt.map (ev2 M)) := by
          rw [hvt, hpv, hz', add_zero, hsel, List.map_drop, hpdE, hov,
            Lvm6.QD.virt_eq hok hlay pw (pt.map (ev2 M)) (by simp [hpt, Rider1.len])]
        have hsRvE : ev2 M sRv = sumF (scal M (q + 8) 4) := by
          rw [hsRv, hz', zero_add, sumF_eq_sum]; simp [scal, List.map_map]; rfl
        have hwGE : ev2 M wG = Ty.wGE st.γ (scal M q 4) := by
          rw [hwG, hγ2, hz', add_zero, hw01, hv23, hrep.hγ]
          unfold Ty.wGE
          have h0' : ((List.range 4).map fun i ↦ ld2 (q + 2 * i)).getD 0 z = ld2 q := rfl
          have h1' : ((List.range 4).map fun i ↦ ld2 (q + 2 * i)).getD 1 z = ld2 (q + 2) := rfl
          have h2' : ((List.range 4).map fun i ↦ ld2 (q + 2 * i)).getD 2 z = ld2 (q + 4) := rfl
          have h3' : ((List.range 4).map fun i ↦ ld2 (q + 2 * i)).getD 3 z = ld2 (q + 6) := rfl
          have h0 : (scal M q 4).getD 0 0 = ev2 M (ld2 q) := rfl
          have h1 : (scal M q 4).getD 1 0 = ev2 M (ld2 (q + 2)) := rfl
          have h2 : (scal M q 4).getD 2 0 = ev2 M (ld2 (q + 4)) := rfl
          have h3 : (scal M q 4).getD 3 0 = ev2 M (ld2 (q + 6)) := rfl
          rw [h0', h1', h2', h3', h0, h1, h2, h3]; ring
        rw [hendF, hz', add_zero, hwGE, hrhs, hsRvE, hvtE]
      · subst hvs hrv
        exact { hrep with hry := rfl, hvs := rfl, hrv := rfl }

/-! ## Generic `runSegsG` and `runSegsG_har` -/

/-- Run a sequence of contiguous segments in LoopIR `BM` at host degree `d ∈ {2, 3}` (`sc2` / `sc4`).
Returns `(boundHostCoords, finalHostClaim, updatedRSt1C)`. -/
def runSegsG (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) (z one : C2) (d : ℕ) :
    List Seg → ℕ → C2 → RSt1C → Cell → BM (List C2 × C2 × RSt1C)
  | [], _, cv, st, _ => pure ([], cv, st)
  | .plain m :: rest, q, cv, st, gate =>
    let sc := if d = 3 then sc4 m q cv else sc2 m q cv
    let q' := layEnd (rep m (rnd d 2)) q
    sc >>= fun lv ↦
    runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d rest q' lv.2 st gate >>= fun r ↦
    pure (lv.1 ++ r.1, r.2.1, r.2.2)
  | .ride r k₀ m false :: rest, q, cv, st, gate =>
    let μ := ld2 (q + 1)
    let qSc := q + 10
    let qB := layEnd (rep m (rnd d 2)) qSc
    let q' := qB + 2
    startValG z one st r k₀ >>= fun sv ↦
    g2Mul μ sv cv >>= fun v0 ↦
    (if d = 3 then sc4 m qSc v0 else sc2 m qSc v0) >>= fun lv ↦
    let b := ld2 qB
    g2Mul μ b lv.2 >>= fun cv' ↦
    let st' := st.setHeld r b (startPtC st r k₀ ++ lv.1)
    runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d rest q' cv' st' gate >>= fun res ↦
    pure (lv.1 ++ res.1, res.2.1, res.2.2)
  | .ride r k₀ m true :: rest, q, cv, st, gate =>
    let μ := ld2 (q + 1)
    let qSc := q + 10
    let qEnd := layEnd (rep m (rnd d 2)) qSc
    let q' := layEnd r.endItems qEnd
    startValG z one st r k₀ >>= fun sv ↦
    g2Mul μ sv cv >>= fun v0 ↦
    (if d = 3 then sc4 m qSc v0 else sc2 m qSc v0) >>= fun lv ↦
    endProg1G Ti pubC ain yIn own ownY B K₁ K₂ z one r qEnd (startPtC st r k₀ ++ lv.1) st gate >>= fun er ↦
    g2Mul μ er.1 lv.2 >>= fun cv' ↦
    runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d rest q' cv' er.2 gate >>= fun res ↦
    pure (lv.1 ++ res.1, res.2.1, res.2.2)

def segsLenQ : List Seg → ℕ
  | [] => 0
  | .plain m :: rest => m + segsLenQ rest
  | .ride _ _ m _ :: rest => m + segsLenQ rest

/-- Lane of the `.wire` end-gadget accumulator (`q + 16`) when `.wire` finishes as the final segment of `ss`. -/
def wireAccLane (d : ℕ) : List Seg → ℕ → Option ℕ
  | [], _ => none
  | .plain m :: rest, q => wireAccLane d rest (layEnd (rep m (rnd d 2)) q)
  | .ride _ _ m false :: rest, q => wireAccLane d rest (layEnd (rep m (rnd d 2)) (q + 10) + 2)
  | [.ride .wire _ m true], q => some (layEnd (rep m (rnd d 2)) (q + 10) + 16)
  | .ride r _ m true :: rest, q =>
    wireAccLane d rest (layEnd r.endItems (layEnd (rep m (rnd d 2)) (q + 10)))

/-- HAR of `runSegsG` for `d = 2` (`count = 3, g = 2`) or `d = 3` (`count = 4, g = 2`). -/
theorem runSegsG_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    (d g : ℕ) (hd : d = 2 ∨ d = 3) (hg : g = 2) (gate : Cell) (hgate : gate.val M = 1) :
    ∀ (ss : List Seg) (q : ℕ) (p p' : QProg), p.steps ss = some p' →
    (∀ r k₀ m fin, .ride r k₀ m fin ∈ ss → r = .wire → k₀ = 0 → p.zcDone = true) →
    ∀ (cv : C2) (sc : RSt1C), RSt1Shape p sc →
    HsA c M (runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d ss q cv sc gate) fun res ↦
      res.1.length = segsLenQ ss ∧ RSt1Shape p' res.2.2 ∧
      (∀ accQ, wireAccLane d ss q = some accQ →
        accOut6 (ain.map (ev2 M), ev2 M yIn) (Lvm6.QK.gdraws M accQ 2)
          (res.2.2.rx.map (ev2 M) ++ res.2.2.ry.map (ev2 M))
          (Lvm6.QK.scal M (accQ + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (accQ + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY)) ∧
      ∀ st : RSt1, RSt1Rep M sc st →
        Runs M (layItems (segsItems d ss) q)
          (runSegs Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) (d + 1) g ss (ev2 M cv) st)
          (fun resV ↦ res.1.map (ev2 M) = resV.1 ∧ ev2 M res.2.1 = resV.2.1 ∧ RSt1Rep M res.2.2 resV.2.2)
  | [], q, p, p', hst, _, cv, sc, hs => by
    simp only [QProg.steps, Option.some.injEq] at hst; subst hst
    exact hsA_pure ⟨rfl, hs, fun _ h ↦ by simp [wireAccLane] at h, fun st hrep ↦ runs_pure ⟨rfl, rfl, hrep⟩⟩
  | .plain m :: rest, q, p, p', hst, hwire, cv, sc, hs => by
    simp only [QProg.steps] at hst
    unfold runSegsG segsLenQ
    have hsc : Hs c M (if d = 3 then sc4 m q cv else sc2 m q cv) fun lv ↦
        lv.1.length = m ∧
        Runs M (layItems (rep m (rnd d 2)) q) (sumcheckE2 g (ev2 M cv) (d + 1) (List.replicate m none))
          (fun lvV ↦ lv.1.map (ev2 M) = lvV.1 ∧ ev2 M lv.2 = lvV.2) := by
      subst hg
      rcases hd with rfl | rfl
      · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc2_len m q cv)
          (hs_mono (sc2_runs 2 (by norm_num) m q cv) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
      · simp only [↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc4_len m q cv)
          (hs_mono (sc4_runs 2 (by norm_num) m q cv) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
    refine hsA_bind (hsA_of_hs hsc) fun lv ⟨hlvLen, hlvRun⟩ ↦
      hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂ hz hone
        d g hd hg gate hgate rest (layEnd (rep m (rnd d 2)) q) p p' hst
        (fun r k₀ m' fin hm ↦ hwire r k₀ m' fin (List.mem_cons_of_mem _ hm)) lv.2 sc hs)
      fun res ⟨hresLen, hresSh, hresTie, hresRun⟩ ↦
        hsA_pure ⟨by simp [hlvLen, hresLen], hresSh, hresTie, fun st hrep ↦ ?_⟩
    simp only [segsItems, List.flatMap_cons, segItems, layItems_append]
    unfold runSegs
    refine runs_bind hlvRun fun lvV ⟨h1, h2⟩ ↦ ?_
    rw [← h2]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (hresRun st hrep)
      fun resV ⟨hr1, hr2, hr3⟩ ↦ runs_pure ⟨by simp [h1, hr1], hr2, hr3⟩
  | .ride r k₀ m false :: rest, q, p, p', hst, hwire, cv, sc, hs => by
    simp only [QProg.steps] at hst
    split_ifs at hst with hk
    unfold runSegsG segsLenQ
    refine hsA_bind (hsA_of_hs (hs_startValG hz hone hs r k₀ (hwire r k₀ m false (List.mem_cons_self ..))))
      fun sv hsv ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 1)) sv cv)) fun v0 hv0 ↦ ?_
    have hsc : Hs c M (if d = 3 then sc4 m (q + 10) v0 else sc2 m (q + 10) v0) fun lv ↦
        lv.1.length = m ∧
        Runs M (layItems (rep m (rnd d 2)) (q + 10)) (sumcheckE2 g (ev2 M v0) (d + 1) (List.replicate m none))
          (fun lvV ↦ lv.1.map (ev2 M) = lvV.1 ∧ ev2 M lv.2 = lvV.2) := by
      subst hg
      rcases hd with rfl | rfl
      · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc2_len m (q + 10) v0)
          (hs_mono (sc2_runs 2 (by norm_num) m (q + 10) v0) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
      · simp only [↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc4_len m (q + 10) v0)
          (hs_mono (sc4_runs 2 (by norm_num) m (q + 10) v0) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
    refine hsA_bind (hsA_of_hs hsc) fun lv ⟨hlvLen, hlvRun⟩ ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 1)) (ld2 (layEnd (rep m (rnd d 2)) (q + 10))) lv.2)) fun cv' hcv' ↦ ?_
    have hsh' : RSt1Shape (p.set r (k₀ + m))
        (sc.setHeld r (ld2 (layEnd (rep m (rnd d 2)) (q + 10))) (startPtC sc r k₀ ++ lv.1)) := by
      refine ⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspPt, ?_, fun r' ↦ ?_, fun hzd ↦ ?_⟩
      · simpa [RSt1C.setHeld, QProg.spLt_set] using hs.hspW
      · simp only [RSt1C.setHeld, QProg.get_set]
        split_ifs
        · rw [List.length_append, startPtC_len hs hk, hlvLen]
        · exact hs.hHeld r'
      · rw [QProg.zcDone_set] at hzd; exact hs.hZc hzd
    have hwire' : ∀ r' k₀' m' fin', .ride r' k₀' m' fin' ∈ rest → r' = .wire → k₀' = 0 →
        (p.set r (k₀ + m)).zcDone = true := fun r' k₀' m' fin' hm hrw hk0 ↦ by
      rw [QProg.zcDone_set]
      exact hwire r' k₀' m' fin' (List.mem_cons_of_mem _ hm) hrw hk0
    refine hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂ hz hone
        d g hd hg gate hgate rest (layEnd (rep m (rnd d 2)) (q + 10) + 2) (p.set r (k₀ + m)) p' hst hwire'
        cv' _ hsh')
      fun res ⟨hresLen, hresSh, hresTie, hresRun⟩ ↦
        hsA_pure ⟨by simp [hlvLen, hresLen], hresSh, hresTie, fun st hrep ↦ ?_⟩
    have hlay' : layItems (segsItems d (.ride r k₀ m false :: rest)) q =
        layItems [.G 1] q ++ (layItems (rep m (rnd d 2)) (q + 10) ++
          (layItems [.E 1] (layEnd (rep m (rnd d 2)) (q + 10)) ++
            layItems (segsItems d rest) (layEnd (rep m (rnd d 2)) (q + 10) + 2))) := by
      simp only [segsItems, List.flatMap_cons, segItems, List.append_assoc, layItems_append]
      rfl
    rw [hlay']
    unfold runSegs
    refine runs_bind (runs_e2Sample' M (by norm_num) q) fun μ hμ ↦ ?_
    have hv0E : ev2 M cv + μ * startVal st r k₀ = ev2 M v0 := by rw [hv0, hsv st hrep, hμ, add_comm]
    rw [hv0E]
    refine runs_bind hlvRun fun lvV ⟨hlv1, hlv2⟩ ↦ ?_
    refine runs_bind (runs_e2Read' M (layEnd (rep m (rnd d 2)) (q + 10))) fun b hb ↦ ?_
    have hcvE : lvV.2 + μ * b = ev2 M cv' := by rw [hcv', hμ, hb, hlv2, add_comm]
    rw [hcvE]
    have hrep' : RSt1Rep M (sc.setHeld r (ld2 (layEnd (rep m (rnd d 2)) (q + 10))) (startPtC sc r k₀ ++ lv.1))
        (st.setHeld r b (startPt st r k₀ ++ lvV.1)) :=
      { hrep with
        hHeldV := fun r' ↦ by
          simp only [RSt1C.setHeld, RSt1.setHeld]
          split_ifs
          · exact hb.symm
          · exact hrep.hHeldV r'
        hHeldP := fun r' ↦ by
          simp only [RSt1C.setHeld, RSt1.setHeld]
          split_ifs
          · rw [List.map_append, startPtC_rep hrep, hlv1]
          · exact hrep.hHeldP r' }
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (hresRun _ hrep')
      fun resV ⟨hr1, hr2, hr3⟩ ↦ runs_pure ⟨by simp [hlv1, hr1], hr2, hr3⟩
  | .ride r k₀ m true :: rest, q, p, p', hst, hwire, cv, sc, hs => by
    simp only [QProg.steps] at hst
    split_ifs at hst with hk
    cases hEnd : p.afterEnd r with
    | none => rw [hEnd] at hst; simp at hst
    | some pm =>
    rw [hEnd, Option.bind_some] at hst
    unfold runSegsG segsLenQ
    refine hsA_bind (hsA_of_hs (hs_startValG hz hone hs r k₀ (hwire r k₀ m true (List.mem_cons_self ..))))
      fun sv hsv ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 1)) sv cv)) fun v0 hv0 ↦ ?_
    have hsc : Hs c M (if d = 3 then sc4 m (q + 10) v0 else sc2 m (q + 10) v0) fun lv ↦
        lv.1.length = m ∧
        Runs M (layItems (rep m (rnd d 2)) (q + 10)) (sumcheckE2 g (ev2 M v0) (d + 1) (List.replicate m none))
          (fun lvV ↦ lv.1.map (ev2 M) = lvV.1 ∧ ev2 M lv.2 = lvV.2) := by
      subst hg
      rcases hd with rfl | rfl
      · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc2_len m (q + 10) v0)
          (hs_mono (sc2_runs 2 (by norm_num) m (q + 10) v0) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
      · simp only [↓reduceIte]
        exact Lvm6.QK.hs_and (hs_sc4_len m (q + 10) v0)
          (hs_mono (sc4_runs 2 (by norm_num) m (q + 10) v0) fun o h ↦ runs_mono h fun r hr ↦ ⟨hr.1.symm, hr.2.symm⟩)
    refine hsA_bind (hsA_of_hs hsc) fun lv ⟨hlvLen, hlvRun⟩ ↦ ?_
    have hptLen : (startPtC sc r k₀ ++ lv.1).length = r.len := by
      rw [List.length_append, startPtC_len hs hk.1, hlvLen, hk.2]
    refine hsA_bind (endProg1G_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
        hz hone hs r hEnd (layEnd (rep m (rnd d 2)) (q + 10)) _ hptLen gate hgate)
      fun er ⟨herSh, herTie, herRun⟩ ↦
      hsA_bind (hsA_of_hs (hs2_mul (ld2 (q + 1)) er.1 lv.2)) fun cv' hcv' ↦ ?_
    have hlay' : layItems (segsItems d (.ride r k₀ m true :: rest)) q =
        layItems [.G 1] q ++ (layItems (rep m (rnd d 2)) (q + 10) ++
          (layItems r.endItems (layEnd (rep m (rnd d 2)) (q + 10)) ++
            layItems (segsItems d rest) (layEnd r.endItems (layEnd (rep m (rnd d 2)) (q + 10))))) := by
      simp only [segsItems, List.flatMap_cons, segItems, List.append_assoc, layItems_append]
      rfl
    cases rest with
    | nil =>
      simp only [QProg.steps, Option.some.injEq] at hst; subst hst
      unfold runSegsG segsLenQ
      refine hsA_bind (hsA_pure (P := fun res ↦ res = ([], cv', er.2)) rfl) fun res hres ↦ hsA_pure ?_
      subst hres
      refine ⟨by simp [hlvLen], herSh, ?_, fun st hrep ↦ ?_⟩
      · intro accQ haccQ
        cases r <;> simp [wireAccLane] at haccQ
        subst haccQ; exact herTie rfl
      · rw [hlay']
        unfold runSegs
        refine runs_bind (runs_e2Sample' M (by norm_num) q) fun μ hμ ↦ ?_
        have hv0E : ev2 M cv + μ * startVal st r k₀ = ev2 M v0 := by rw [hv0, hsv st hrep, hμ, add_comm]
        rw [hv0E]
        refine runs_bind hlvRun fun lvV ⟨hlv1, hlv2⟩ ↦ ?_
        have hptE : (startPtC sc r k₀ ++ lv.1).map (ev2 M) = startPt st r k₀ ++ lvV.1 := by
          rw [List.map_append, startPtC_rep hrep, hlv1]
        rw [← hptE]
        refine runs_bind (herRun st hrep) fun erV ⟨her1, herRep⟩ ↦ ?_
        have hcvE : lvV.2 + μ * erV.1 = ev2 M cv' := by rw [hcv', hμ, her1, hlv2, add_comm]
        rw [hcvE]
        refine runs_bind' (l₂ := []) (List.append_nil _).symm
          (runs_pure (P := fun x ↦ x = ([], ev2 M cv', erV.2)) rfl) fun resV hresV ↦ ?_
        subst hresV
        exact runs_pure ⟨by simp [hlv1], rfl, herRep⟩
    | cons s0 rest' =>
      have hwire' : ∀ r' k₀' m' fin', .ride r' k₀' m' fin' ∈ (s0 :: rest') → r' = .wire → k₀' = 0 →
          pm.zcDone = true := fun r' k₀' m' fin' hm hrw hk0 ↦ by
        have hz0 := hwire r' k₀' m' fin' (List.mem_cons_of_mem _ hm) hrw hk0
        cases r <;> simp only [QProg.afterEnd] at hEnd
        all_goals try (simp only [Option.some.injEq] at hEnd; subst hEnd; exact hz0)
        all_goals try (split_ifs at hEnd; simp only [Option.some.injEq] at hEnd; subst hEnd; exact hz0)
        simp only [Option.some.injEq] at hEnd; subst hEnd; rfl
      refine hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂ hz hone
          d g hd hg gate hgate (s0 :: rest') (layEnd r.endItems (layEnd (rep m (rnd d 2)) (q + 10))) pm p' hst hwire'
          cv' er.2 herSh)
        fun res ⟨hresLen, hresSh, hresTie, hresRun⟩ ↦
          hsA_pure ⟨by simp [hlvLen, hresLen], hresSh, fun accQ haccQ ↦ hresTie accQ (by
            cases r <;> simpa [wireAccLane] using haccQ), fun st hrep ↦ ?_⟩
      rw [hlay']
      unfold runSegs
      refine runs_bind (runs_e2Sample' M (by norm_num) q) fun μ hμ ↦ ?_
      have hv0E : ev2 M cv + μ * startVal st r k₀ = ev2 M v0 := by rw [hv0, hsv st hrep, hμ, add_comm]
      rw [hv0E]
      refine runs_bind hlvRun fun lvV ⟨hlv1, hlv2⟩ ↦ ?_
      have hptE : (startPtC sc r k₀ ++ lv.1).map (ev2 M) = startPt st r k₀ ++ lvV.1 := by
        rw [List.map_append, startPtC_rep hrep, hlv1]
      rw [← hptE]
      refine runs_bind (herRun st hrep) fun erV ⟨her1, herRep⟩ ↦ ?_
      have hcvE : lvV.2 + μ * erV.1 = ev2 M cv' := by rw [hcv', hμ, her1, hlv2, add_comm]
      rw [hcvE]
      refine runs_bind' (l₂ := []) (List.append_nil _).symm (hresRun erV.2 herRep)
        fun resV ⟨hr1, hr2, hr3⟩ ↦ runs_pure ⟨by simp [hlv1, hr1], hr2, hr3⟩

end Helpers

end Lvm6.RideH1.Q
