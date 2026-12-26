-- New for M-c5b (C7 stage 2, package 5): the riders' state in cells, the equality-prefix gadget, the start gadgets
-- and the end gadgets of the zerocheck, the sponge's layers, its input end, its middle chain and the link.
import Lvm6NodeBK
import Lvm6QRideLs
import Lvm6QKMid
import Lvm6QKLink
import Lvm6QKEnd

/-!
# Per-rider start and end gadgets (all riders but the wiring)

* **`RStC`**: the driver state `RideP.RSt` in cells (the claim `cl` as `ClaimC`), plus the wiring end's record
  (`wired`, `accRxy`: the accumulator deferral, see `Lvm6QRideEndW`). **`RStV M o`**: the state the cells stand for;
  **`RStRep M o d`** := `RStV M o = d ∧ WOk o.cl.w`.
* **`eqPreG`** (GADGETS.md's equality-prefix gadget): `Π (1 + r_i + a_i)`, two `g2Add` and one `g2Mul` per factor;
  **`hs_eqPreG`**.
* End gadgets, each with its statement in `EndHyp`'s form (`Keeps`: the wiring record is untouched):
  `zcEndG` (`eqPre(τ, pt)·(A·B + C)`), `spLEndG` (a sponge layer's tail, the dot dispatched on the carried weights,
  `spLDotG`), `spEndEndG` (`Σ_z spWtB·s_z`, today's `spTotMultiG`), `spOutEndG` (`midWtB·c_out`, today's
  `spMidGMulti` weight), `linkEndG` (today's `ksLinkG6` closing over `SP.contRows6`). A static shape condition
  that the schedule always meets is checked by `if`; its other branch asserts `1 = 0` (`failE`), so it never
  yields rows in the generated circuit and makes the statement vacuous.
* Start gadgets: **`startRG`**, **`hs_startRG`** (`RideP.drvStart`).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

/-! ## The riders' state in cells -/

/-- **The driver state in cells** (`RideP.RSt`), with the wiring end's record (`wired`, `accRxy`). -/
structure RStC where
  τ : List C2
  rx : List C2
  abc : List C2
  γ : C2
  ry : List C2
  vs : List C2
  rv : List C2
  r : List C2
  v : List C2
  sl : List C2
  cst : C2
  kchal : List C2
  cl : ClaimC
  ϱm : List C2
  cout : C2
  enϱ : List C2
  enPt : List C2
  enS : List C2
  lpt : List C2
  lfin : C2
  vals : List C2
  wired : Bool
  accRxy : List C2

/-- The state the cells stand for. -/
def RStV (M : Mem) (o : RStC) : RideP.RSt where
  τ := o.τ.map (ev2 M)
  rx := o.rx.map (ev2 M)
  abc := o.abc.map (ev2 M)
  γ := ev2 M o.γ
  ry := o.ry.map (ev2 M)
  vs := o.vs.map (ev2 M)
  rv := o.rv.map (ev2 M)
  r := o.r.map (ev2 M)
  v := o.v.map (ev2 M)
  sl := o.sl.map (ev2 M)
  cst := ev2 M o.cst
  kchal := o.kchal.map (ev2 M)
  cl := claimV M o.cl
  ϱm := o.ϱm.map (ev2 M)
  cout := ev2 M o.cout
  en := ⟨o.enϱ.map (ev2 M), o.enPt.map (ev2 M), o.enS.map (ev2 M)⟩
  lpt := o.lpt.map (ev2 M)
  lfin := ev2 M o.lfin
  vals := o.vals.map (ev2 M)

/-- **The cells represent the driver state** (`DR` of the generic statements); the carried claim is of
either kind. -/
abbrev RStRep (M : Mem) (o : RStC) (d : RideP.RSt) : Prop := RStV M o = d ∧ WOk o.cl.w

/-- An end gadget leaves the wiring record alone. -/
abbrev Keeps (dC o : RStC) : Prop := o.wired = dC.wired ∧ o.accRxy = dC.accRxy

theorem hs_imp {α : Type} {g : BM α} {P : Prop} {Q : α → Prop} (h : P → Hs c M g Q) :
    Hs c M g fun o ↦ P → Q o :=
  fun p hh hp ↦ h hp p hh

/-- The failing branch of a static shape check: asserts `1 = 0`. -/
def failE {α : Type} (x : α) (one : C2) (gate : Cell) : BM α := g2Assert one gate >>= fun _ ↦ pure x

theorem hsA_failE {α : Type} {x : α} {one : C2} {gate : Cell} (hone : one.val M = 1) (hg : gate.val M = 1)
    {P : α → Prop} : HsA c M (failE x one gate) P :=
  hsA_bind (hsA_g2Assert one gate hg) fun _ h ↦ absurd (hone.symm.trans h) one_ne_zero

/-! ## The equality-prefix gadget -/

/-- **`Π_i (1 + r_i + a_i)`** over the cell pairs (`RideS.eqPre`). -/
def eqPreG (z one : C2) : List C2 → List C2 → BM C2
  | r :: rs, x :: xs => eqPreG z one rs xs >>= fun rest ↦ g2Add one r >>= fun t ↦ g2Add t x >>= fun u ↦
      g2Mul u rest z
  | [], _ => pure one
  | _ :: _, [] => pure one

theorem hs_eqPreG {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) : ∀ rC accC : List C2,
    Hs c M (eqPreG z one rC accC) fun o ↦ ev2 M o = RideS.eqPre (rC.map (ev2 M)) (accC.map (ev2 M))
  | r :: rs, x :: xs => hs_bind (hs_eqPreG hz0 hone0 rs xs) fun rest hr ↦ hs_bind (hs2_add _ _) fun t ht ↦
      hs_bind (hs2_add _ _) fun u hu ↦ hs_mono (hs2_mul _ _ _) fun o ho ↦ by
        rw [ho, hu, ht, hr, ev2_zero hz0, ev2_one' hone0, add_zero]
        simp only [List.map_cons, RideS.eqPre]
  | [], _ => hs_pure (ev2_one' hone0)
  | _ :: _, [] => hs_pure (ev2_one' hone0)

/-! ## The zerocheck's end -/

/-- **zc's end**: `A B C` at `a`, `a + 2`, `a + 4`, `γ`'s answer at `a + 7`; `endF = eqPre(τ, pt)·(A·B + C)`. -/
def zcEndG (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) : BM (C2 × RStC) :=
  eqPreG z one dC.τ ptC >>= fun e ↦ g2Mul (ld2 a) (ld2 (a + 2)) (ld2 (a + 4)) >>= fun ab ↦ g2Mul e ab z >>= fun f ↦
    pure (f, { dC with rx := ptC, abc := [ld2 a, ld2 (a + 2), ld2 (a + 4)], γ := ld2 (a + 2 * 3 + 1) })

theorem scal3 (a : ℕ) : scal M a 3 = [ev2 M (ld2 a), ev2 M (ld2 (a + 2)), ev2 M (ld2 (a + 4))] := by
  simp [scal, List.range_succ]

theorem zcEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) (ptC : List C2) (dC : RStC) (a : ℕ) :
    Hs c M (zcEndG z one ptC dC a) fun o ↦ Keeps dC o.2 ∧ ∀ d, RStRep M dC d →
      Runs M (layItems (RideP.endItems .zc) a) (RideP.drvEnd Ti pw acc .zc (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2) := by
  unfold zcEndG
  refine hs_bind (hs_eqPreG hz0 hone0 _ _) fun e he ↦ hs_bind (hs2_mul _ _ _) fun ab hab ↦
    hs_bind (hs2_mul _ _ _) fun f hf ↦ hs_pure ⟨⟨rfl, rfl⟩, ?_⟩
  rintro d ⟨rfl, hw⟩
  have hv := scal3 (M := M) a
  show Runs M ((List.range 3).map (fun i ↦ LEv.e (a + 2 * i)) ++
    ([LEv.k (a + 2 * 3), LEv.d (a + 2 * 3 + 1) 2] ++ [])) _ _
  simp only [RideP.drvEnd]
  refine runs_bind' rfl (runs_e2Reads M 3 a) fun v hv' ↦ ?_
  subst hv'
  refine runs_bind' (l₂ := []) rfl (runs_e2Sample M (g := 2) (by norm_num) (a + 2 * 3)) fun γ hγ ↦ ?_
  subst hγ
  refine runs_pure ⟨?_, ?_, hw⟩
  · dsimp only
    rw [hf, hab, he, ev2_zero hz0, add_zero, hv] <;> rfl
  · rw [hv] <;> rfl

/-! ## A sponge layer's end -/

/-- The final-check weight `⟨eq(lp), w⟩` on the two kinds of carried weights (`layer6MultiG`'s dispatch). -/
def spLDotG (z one : C2) : WRep → List C2 → BM C2
  | .first rl, lp => g2EqTab z [one] rl >>= fun B ↦ firstDotG z one B lp
  | .lt pos β, lp => g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      ltDotG z one B (pos.take 6) lp
  | .ot _ _, _ => pure z

theorem hs_spLDotG {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (w : WRep) (hw : WOk w) (lp : List C2) (hlp : lp.length = 11) :
    Hs c M (spLDotG z one w lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) (wOf M w) := by
  rcases hw with ⟨pos, β, rfl, hl⟩ | ⟨rl, rfl⟩
  · simp only [spLDotG]
    refine hs_bind (hs_tab hz0 hone0 _) fun eL heL ↦ hs_bind (hs_laneWG hz0 β pos eL heL) fun B hB ↦
      hs_mono (hs_ltDotG hz0 hone0 B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
    rw [hd, wOf, batchW_eq (p := pos.map (ev2 M)) (by simp [hl]), List.map_take]
  · simp only [spLDotG]
    refine hs_bind (hs_tab hz0 hone0 rl) fun B hB ↦
      hs_mono (hs_firstDotG hz0 hone0 B _ hB lp hlp) fun d hd ↦ ?_
    rw [hd, wOf, firstW_eq]

/-- **A sponge layer's end** (`spL0..2`): `t₀ t₁ t₂` at `a`, `a + 2`, `a + 4`, `β`'s answer at `a + 7`;
`endF = eqPre(point, pt_{<k})·⟨eq(pt_{≥k}), w⟩·(t₀ + (1 + t₁)·t₂)`, the next claim `layerTailB`'s. -/
def spLEndG (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  if (ptC.drop dC.cl.point.length).length = 11 then
    spLDotG z one dC.cl.w (ptC.drop dC.cl.point.length) >>= fun dot ↦
    eqPreG z one dC.cl.point (ptC.take dC.cl.point.length) >>= fun ep ↦
    g2One (ld2 (a + 2)) >>= fun t1' ↦ g2Mul t1' (ld2 (a + 4)) (ld2 a) >>= fun m ↦
    g2Mul dot m z >>= fun dm ↦ g2Mul ep dm z >>= fun f ↦
    g2Mul (ld2 (a + 2 * 3 + 1)) (ld2 (a + 4)) (ld2 (a + 2)) >>= fun tt ↦
    g2Mul (ld2 (a + 2 * 3 + 1)) tt (ld2 a) >>= fun v' ↦
    pure (f, { dC with cl := ⟨v', [], ptC.take dC.cl.point.length,
      .lt (ptC.drop dC.cl.point.length) (ld2 (a + 2 * 3 + 1))⟩ })
  else failE (z, dC) one gate

theorem spLEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) {gate : Cell} (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (spLEndG z one ptC dC a gate) fun o ↦ Keeps dC o.2 ∧ ∀ d, RStRep M dC d →
      Runs M (layItems [.E 3, .G 2] a) (RideP.spLayerEnd (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2) := by
  unfold spLEndG
  split_ifs with hl
  swap
  · exact hsA_failE hone0 hg
  refine hsA_of_hs ?_
  refine hs_bind (hs_imp fun hw ↦ hs_spLDotG hz0 hone0 dC.cl.w hw _ hl) fun dot hdot ↦
    hs_bind (hs_eqPreG hz0 hone0 _ _) fun ep hep ↦ hs_bind (hs2_one _) fun t1' ht1' ↦
    hs_bind (hs2_mul _ _ _) fun m hm ↦ hs_bind (hs2_mul _ _ _) fun dm hdm ↦
    hs_bind (hs2_mul _ _ _) fun f hf ↦ hs_bind (hs2_mul _ _ _) fun tt htt ↦
    hs_bind (hs2_mul _ _ _) fun v' hv' ↦ hs_pure ⟨⟨rfl, rfl⟩, ?_⟩
  rintro d ⟨rfl, hw⟩
  have hv := scal3 (M := M) a
  have hv'' : ev2 M v' = ev2 M (ld2 a) + ev2 M (ld2 (a + 2 * 3 + 1)) *
      (ev2 M (ld2 (a + 2)) + ev2 M (ld2 (a + 2 * 3 + 1)) * ev2 M (ld2 (a + 4))) := by
    rw [hv', htt]; ring
  show Runs M ((List.range 3).map (fun i ↦ LEv.e (a + 2 * i)) ++
    ([LEv.k (a + 2 * 3), LEv.d (a + 2 * 3 + 1) 2] ++ [])) _ _
  unfold RideP.spLayerEnd
  refine runs_bind' rfl (runs_e2Reads M 3 a) fun t ht ↦ ?_
  subst ht
  refine runs_bind' (l₂ := []) rfl (runs_e2Sample M (g := 2) (by norm_num) (a + 2 * 3)) fun β hβ ↦ ?_
  subst hβ
  refine runs_pure ⟨?_, ?_, Or.inl ⟨_, _, rfl, hl⟩⟩
  · dsimp only
    simp only [hf, hdm, hm, ht1', hep, hdot hw, ev2_zero hz0, add_zero, hv, RStV, claimV, List.map_take,
      List.map_drop, List.length_map, List.getD_cons_zero, List.getD_cons_succ]
    ring
  · have hcl : claimV M ⟨v', [], ptC.take dC.cl.point.length,
        .lt (ptC.drop dC.cl.point.length) (ld2 (a + 2 * 3 + 1))⟩ =
        ⟨(scal M a 3).getD 0 0 + ev2 M (ld2 (a + 2 * 3 + 1)) * ((scal M a 3).getD 1 0 +
          ev2 M (ld2 (a + 2 * 3 + 1)) * (scal M a 3).getD 2 0), [],
          (ptC.map (ev2 M)).take (dC.cl.point.map (ev2 M)).length,
          linearTransposeF (batchWF ((ptC.map (ev2 M)).drop (dC.cl.point.map (ev2 M)).length)
            (ev2 M (ld2 (a + 2 * 3 + 1))))⟩ := by
      rw [hv]
      simp only [claimV, wOf, hv'', List.map_nil, List.map_take, List.map_drop, List.length_map,
        List.getD_cons_zero, List.getD_cons_succ]
    exact congrArg (fun cl ↦ { RStV M dC with cl := cl }) hcl

/-! ## The sponge's input end -/

/-- The 64 slices' cells from lane `a`. -/
def slA (a : ℕ) : List C2 := (List.range 64).map fun i ↦ ld2 (a + 2 * i)

/-- **The sponge's input end** (`spEnd`): the slices from `a`; `endF = Σ_z spWtB(point_{≥12}, w, pt, z)·s_z`
(today's `spTotMultiG`) on the `lt` weights the last layer leaves. -/
def spEndEndG (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  match dC.cl.w with
  | .lt pos β =>
    if pos.length = 11 ∧ (dC.cl.point.drop 12).length = 2 ∧ ptC.length = 8 then
      En.wDataG z one pos β >>= fun wd ↦
      En.spTotMultiG z one wd.1 wd.2 (slA a) (dC.cl.point.drop 12) ptC >>= fun tot ↦
      pure (tot, { dC with enϱ := ptC, enPt := dC.cl.point.take 12 ++ ptC, enS := slA a })
    else failE (z, dC) one gate
  | .first _ => failE (z, dC) one gate
  | .ot _ _ => failE (z, dC) one gate

theorem spEndEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) {gate : Cell}
    (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (spEndEndG z one ptC dC a gate) fun o ↦ Keeps dC o.2 ∧ ∀ d, RStRep M dC d →
      Runs M (layItems (RideP.endItems .spEnd) a) (RideP.drvEnd Ti pw acc .spEnd (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2) := by
  unfold spEndEndG
  cases hcw : dC.cl.w with
  | first rl => exact hsA_failE hone0 hg
  | ot _ _ => exact hsA_failE hone0 hg
  | lt pos β =>
    dsimp only
    split_ifs with h
    swap
    · exact hsA_failE hone0 hg
    obtain ⟨hpl, hrs, hpt⟩ := h
    refine hsA_of_hs (hs_bind (En.hs_wDataG hz0 hone0 pos β) fun wd hwd ↦ ?_)
    obtain ⟨hta, hbc⟩ := hwd
    refine hs_bind (En.hs_spTotMultiG hz0 hone0 wd.1 wd.2 (slA a) _ _ hta hbc _ ptC hrs hpt) fun tot htot ↦
      hs_pure ⟨⟨rfl, rfl⟩, ?_⟩
    rintro d ⟨rfl, hw⟩
    have hW : wOf M dC.cl.w = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
        (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
      rw [hcw, wOf, batchW_eq (by rw [List.length_map, hpl])]
    show Runs M ((List.range 64).map (fun i ↦ LEv.e (a + 2 * i)) ++ []) _ _
    simp only [RideP.drvEnd]
    refine runs_bind' rfl (runs_e2Reads M 64 a) fun s hs ↦ ?_
    subst hs
    refine runs_pure ⟨?_, ?_, hw⟩
    · dsimp only
      rw [htot]
      simp only [RStV, claimV, hW, List.map_drop, slA, scal, List.map_map, Function.comp_def] <;> rfl
    · have hen : (⟨ptC.map (ev2 M), (dC.cl.point.take 12 ++ ptC).map (ev2 M), (slA a).map (ev2 M)⟩ : EndOut) =
          ⟨ptC.map (ev2 M), (dC.cl.point.map (ev2 M)).take 12 ++ ptC.map (ev2 M), scal M a 64⟩ := by
        simp only [List.map_append, List.map_take, slA, List.map_map] <;> rfl
      exact congrArg (fun en ↦ { RStV M dC with en := en }) hen

/-! ## The sponge's middle chain -/

/-- **The middle chain's end** (`spOut`): `c_out` at `a`; `endF = midWtB(sl_{<2}, sl_{≥2}, pt)·c_out` (the weight
of today's `spMidGMulti`). -/
def spOutEndG (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  if ptC.length = 8 ∧ dC.sl.length = 7 then
    g2EqTab z [one] ptC >>= fun tab ↦ g2EqTab z [one] (dC.sl.take 2) >>= fun segs ↦
    g2EqTab z [one] (dC.sl.drop 2) >>= fun lanes ↦
    mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 3) >>= fun ms ↦
    g2Dot z ((List.range 3).map fun m ↦ (segs.getD m default, ms.getD m default)) >>= fun w ↦
    g2Mul w (ld2 a) z >>= fun e ↦ pure (e, { dC with ϱm := ptC, cout := ld2 a })
  else failE (z, dC) one gate

theorem spOutEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) {gate : Cell}
    (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (spOutEndG z one ptC dC a gate) fun o ↦ Keeps dC o.2 ∧ ∀ d, RStRep M dC d →
      Runs M (layItems (RideP.endItems .spOut) a) (RideP.drvEnd Ti pw acc .spOut (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2) := by
  unfold spOutEndG
  split_ifs with h
  swap
  · exact hsA_failE hone0 hg
  obtain ⟨hpl, hsl⟩ := h
  refine hsA_of_hs ?_
  refine hs_bind (hs_tab hz0 hone0 ptC) fun tab htab ↦ hs_bind (hs_tab hz0 hone0 _) fun segs hsegs ↦
    hs_bind (hs_tab hz0 hone0 _) fun lanes hlan ↦ ?_
  have hms : Hs c M (mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 3))
      (fun ms ↦ ms.map (ev2 M) = (List.range 3).map fun m ↦
        ∑ l ∈ range 25, ev2 M (tab.getD (25 * (m + 1) + l) default) * ev2 M (lanes.getD l default)) :=
    hsM_mapB _ _ _ fun m _ ↦ hs_mono (hs_g2Dot z _) fun r hr ↦ by
      rw [ev2, hr, hz0, zero_add, ev2_sum, List.map_map, List.map_map, ← lsum_range']
      congr 1
      exact List.map_congr_left fun l _ ↦ by simp [ev2, FE2.fe2_mul_eq]
  refine hs_bind hms fun ms hms' ↦ hs_bind (hs_g2Dot _ _) fun w hw ↦ hs_bind (hs2_mul _ _ _) fun e he ↦
    hs_pure ⟨⟨rfl, rfl⟩, ?_⟩
  rw [List.map_take] at hsegs
  rw [List.map_drop] at hlan
  have hrs : ((dC.sl.map (ev2 M)).take 2).length = 2 := by simp [hsl]
  have hrl : ((dC.sl.map (ev2 M)).drop 2).length = 5 := by simp [hsl]
  have hlen : (ptC.map (ev2 M)).length = 8 := by simp [hpl]
  have hw' : ev2 M w = Lvm6.KB.midWtB ((dC.sl.map (ev2 M)).take 2) ((dC.sl.map (ev2 M)).drop 2)
      (ptC.map (ev2 M)) := by
    rw [ev2, hw, hz0, zero_add, ev2_sum, List.map_map, List.map_map, lsum_range', Lvm6.KB.midWtB]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 3 := mem_range.mp hm
    have h1 : ev2 M (segs.getD m default) = eqAtF ((dC.sl.map (ev2 M)).take 2) m := by
      rw [ev2_getD hsegs (by rw [eqKernelF_length, hrs]; norm_num; omega), eqKernelF_getD,
        if_pos (by rw [hrs]; norm_num; omega)]
    have h2 : ev2 M (ms.getD m default) = ∑ l ∈ range 25, eqAtF (ptC.map (ev2 M)) (25 * (m + 1) + l) *
        eqAtF ((dC.sl.map (ev2 M)).drop 2) l := by
      rw [ev2_getD hms' (by simp [hm']), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hm']
      simp only [Option.map_some, Option.getD_some]
      refine sum_congr rfl fun l hl ↦ ?_
      have hl' : l < 25 := mem_range.mp hl
      rw [ev2_getD htab (by rw [eqKernelF_length, hlen]; norm_num; omega),
        ev2_getD hlan (by rw [eqKernelF_length, hrl]; norm_num; omega),
        eqKernelF_getD, eqKernelF_getD, if_pos (by rw [hlen]; norm_num; omega),
        if_pos (by rw [hrl]; norm_num; omega)]
    simp only [Function.comp_apply, FE2.fe2_mul_eq]
    exact congrArg₂ (· * ·) h1 h2
  rintro d ⟨rfl, hwk⟩
  show Runs M (layItems [.E 1] a) _ _
  simp only [RideP.drvEnd]
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Read' M a) fun cout hc ↦ ?_
  subst hc
  refine runs_pure ⟨?_, rfl, hwk⟩
  dsimp only
  rw [he, hw', ev2_zero hz0, add_zero] <;> rfl

/-! ## The link -/

/-- **The link's end**: its four values at `a`, `a + 2`, `a + 4`, `a + 6`; `endF` = `ksLinkProgE2`'s closing over
`SP.contRows2` (`ksLinkG6`'s right side, rows `[1, 2930) ∪ [3472, 3503) ∪ [3937, 3968)`). -/
def linkEndG (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  if (dC.kchal.take 12).length = 12 ∧ ptC.length = 12 then
    g2PreRec z (dC.kchal.take 12) ptC (Lvm6.nodeB - 1) (z, z, one) >>= fun p1 ↦
    g2PreRec z (dC.kchal.take 12) ptC (3471 + 31) (z, z, one) >>= fun p2 ↦
    g2PreRec z (dC.kchal.take 12) ptC 3471 (z, z, one) >>= fun p3 ↦
    g2PreRec z (dC.kchal.take 12) ptC (3936 + 31) (z, z, one) >>= fun p4 ↦
    g2PreRec z (dC.kchal.take 12) ptC 3936 (z, z, one) >>= fun p5 ↦
    g2Add p1.1 p2.1 >>= fun s12 ↦ g2Add s12 p3.1 >>= fun s3 ↦ g2Add s3 p4.1 >>= fun s4 ↦
    g2Add s4 p5.1 >>= fun cs ↦
    g2EqEval z one (dC.kchal.take 12) ptC >>= fun ee ↦
    g2Prod z one (ptC.drop 10) >>= fun sel ↦
    g2Add (ld2 (a + 2)) (ld2 (a + 4)) >>= fun im ↦
    g2Mul sel (ld2 (a + 6)) im >>= fun inner ↦
    g2Mul ee inner z >>= fun t1 ↦
    g2Mul cs (ld2 a) t1 >>= fun e ↦
    pure (e, { dC with lpt := ptC, lfin := e, vals := [ld2 a, ld2 (a + 2), ld2 (a + 4), ld2 (a + 6)] })
  else failE (z, dC) one gate

theorem scal4 (a : ℕ) : scal M a 4 =
    [ev2 M (ld2 a), ev2 M (ld2 (a + 2)), ev2 M (ld2 (a + 4)), ev2 M (ld2 (a + 6))] := by
  simp [scal, List.range_succ]

theorem linkEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) {gate : Cell}
    (hg : gate.val M = 1) (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (linkEndG z one ptC dC a gate) fun o ↦ Keeps dC o.2 ∧ ∀ d, RStRep M dC d →
      Runs M (layItems (RideP.endItems .link) a) (RideP.drvEnd Ti pw acc .link (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2) := by
  unfold linkEndG
  split_ifs with h
  swap
  · exact hsA_failE hone0 hg
  obtain ⟨hlr0, hpl⟩ := h
  refine hsA_of_hs ?_
  have hlr : ((dC.kchal.take 12).map (C2.val M)).length = 12 := by rw [List.length_map, hlr0]
  have hl' : (ptC.map (C2.val M)).length = 12 := by rw [List.length_map, hpl]
  refine hs_bind (hs_g2PreRec hz0 hone0 _ _ (Lvm6.nodeB - 1)) fun p1 hp1 ↦ ?_
  refine hs_bind (hs_g2PreRec hz0 hone0 _ _ (3471 + 31)) fun p2 hp2 ↦ ?_
  refine hs_bind (hs_g2PreRec hz0 hone0 _ _ 3471) fun p3 hp3 ↦ ?_
  refine hs_bind (hs_g2PreRec hz0 hone0 _ _ (3936 + 31)) fun p4 hp4 ↦ ?_
  refine hs_bind (hs_g2PreRec hz0 hone0 _ _ 3936) fun p5 hp5 ↦ ?_
  rw [preCFF_eq _ _ (Lvm6.nodeB - 1) (by rw [hlr, hl']) (by rw [hlr]; norm_num [Lvm6.nodeB])] at hp1
  rw [preCFF_eq _ _ (3471 + 31) (by rw [hlr, hl']) (by rw [hlr]; norm_num)] at hp2
  rw [preCFF_eq _ _ 3471 (by rw [hlr, hl']) (by rw [hlr]; norm_num)] at hp3
  rw [preCFF_eq _ _ (3936 + 31) (by rw [hlr, hl']) (by rw [hlr]; norm_num)] at hp4
  rw [preCFF_eq _ _ 3936 (by rw [hlr, hl']) (by rw [hlr]; norm_num)] at hp5
  simp only [Prod.mk.injEq] at hp1 hp2 hp3 hp4 hp5
  refine hs_bind (hs_g2Add _ _) fun s12 h12 ↦ hs_bind (hs_g2Add _ _) fun s3 h3 ↦
    hs_bind (hs_g2Add _ _) fun s4 h4 ↦ hs_bind (hs_g2Add _ _) fun cs hcs ↦ ?_
  refine hs_bind (hs_g2EqEval hz0 one _ _ (by rw [hlr0, hpl])) fun ee hee ↦ ?_
  refine hs_bind (hs_g2Prod hz0 one _) fun sel hsel ↦ ?_
  refine hs_bind (hs_g2Add _ _) fun im him ↦ hs_bind (hs_g2Mul _ _ _) fun inner hin ↦ ?_
  refine hs_bind (hs_g2Mul _ _ _) fun t1 ht1 ↦ hs_bind (hs_g2Mul _ _ _) fun e he ↦
    hs_pure ⟨⟨rfl, rfl⟩, ?_⟩
  have hfin : e.val M = contShiftF (rowsBK2 Lvm6.nodeB 3471 3936) ((dC.kchal.take 12).map (C2.val M))
      (ptC.map (C2.val M)) * (ld2 a).val M + eqEvalF ((dC.kchal.take 12).map (C2.val M)) (ptC.map (C2.val M)) *
        ((ld2 (a + 2)).val M + (ld2 (a + 4)).val M + selXF 10 (ptC.map (C2.val M)) * (ld2 (a + 6)).val M) := by
    have hsel' : sel.val M = selXF 10 (ptC.map (C2.val M)) := by
      rw [hsel, hone0, one_mul, selXF, prodF_eq, List.map_drop]
    rw [he, ht1, hin, him, hsel', hee, hone0, one_mul, hz0, add_zero, hcs, h4, h3, h12,
      contShiftF_pre2, contShiftF_pre, ← hp1.1, ← hp2.1, ← hp3.1, ← hp4.1, ← hp5.1]
    ring
  rintro d ⟨rfl, hwk⟩
  have hfin' := congrArg FE2.toE2 hfin
  simp only [FE2.toE2_add, FE2.fe2_mul_eq, toE2_contShiftF, toE2_eqEvalF, toE2_selXF,
    List.map_map] at hfin'
  have hv := scal4 (M := M) a
  have hvl : ([ld2 a, ld2 (a + 2), ld2 (a + 4), ld2 (a + 6)] : List C2).map (ev2 M) = scal M a 4 := by
    rw [hv]; rfl
  have he' : ev2 M e = contShiftF SP.contRows2 ((dC.kchal.map (ev2 M)).take 12) (ptC.map (ev2 M)) *
      (scal M a 4).getD 0 0 + eqEvalF ((dC.kchal.map (ev2 M)).take 12) (ptC.map (ev2 M)) *
        ((scal M a 4).getD 1 0 + (scal M a 4).getD 2 0 + selXF 10 (ptC.map (ev2 M)) * (scal M a 4).getD 3 0) := by
    rw [show SP.contRows2 = rowsBK2 Lvm6.nodeB 3471 3936 from rfl, hv, ← List.map_take]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact hfin'
  show Runs M ((List.range 4).map (fun i ↦ LEv.e (a + 2 * i)) ++ []) _ _
  simp only [RideP.drvEnd]
  refine runs_bind' rfl (runs_e2Reads M 4 a) fun vs hvs ↦ ?_
  subst hvs
  refine runs_pure ⟨he', ?_, hwk⟩
  show RStV M _ = _
  simp only [RStV, hvl, he']

/-! ## The start gadgets -/

/-- The iota weights of a sponge layer's start, dispatched on the carried weights (`layWMulti`'s). -/
def spLIotaW (z one : C2) (step : ℕ) (point : List C2) : WRep → BM C2
  | .first rl => g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦ iotaMultiG z one 12 step point fs
  | .lt pos β => g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦ iotaMultiG z one 12 step point fs
  | .ot _ _ => pure z

theorem hs_spLIotaW {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (step : ℕ) (hs : step < 6) (cl : ClaimC) (hw : WOk cl.w) :
    Hs c M (spLIotaW z one step cl.point cl.w) fun r ↦ ev2 M r = Lvm6.KB.iotaSB 12 step (claimV M cl) := by
  have hW : (claimV M cl).weights = wOf M cl.w := rfl
  rcases hw with ⟨pos, β, hcw, hl⟩ | ⟨rl, hcw⟩
  · rw [hcw] at hW ⊢
    simp only [spLIotaW]
    have hW' : wOf M (.lt pos β) = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
        (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
      rw [wOf, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
    refine hs_bind (hs_tab hz0 hone0 _) fun eL heL ↦ hs_bind (hs_laneWG hz0 β pos eL heL) fun B hB ↦
      hs_bind (hs_tab hz0 hone0 _) fun A hA ↦ hs_bind (hs_ltIotaG hz0 B _ hB A _ hA) fun fs hfs ↦
      hs_iotaMultiG hz0 hone0 12 step hs cl.point fs (claimV M cl) rfl ?_
    rw [hfs, hW, hW', List.map_take]
  · rw [hcw] at hW ⊢
    simp only [spLIotaW]
    refine hs_bind (hs_tab hz0 hone0 rl) fun B hB ↦ hs_bind (hs_firstIotaG hz0 B _ hB) fun fs hfs ↦
      hs_iotaMultiG hz0 hone0 12 step hs cl.point fs (claimV M cl) rfl ?_
    rw [hfs, hW, wOf, firstW_eq]

/-- The wiring's start `wBatchE γ abc`. -/
def wireStartG (z : C2) (dC : RStC) : BM C2 :=
  g2Mul dC.γ dC.γ z >>= fun γ2 ↦ g2Mul dC.γ (dC.abc.getD 1 z) (dC.abc.getD 0 z) >>= fun t1 ↦
    g2Mul γ2 (dC.abc.getD 2 z) t1

/-- **The start gadgets** (`drvStart` in cells). -/
def startRG (z one : C2) (r : Ride.Rider) (dC : RStC) : BM C2 :=
  match r with
  | .zc => pure z
  | .wire => wireStartG z dC
  | .spL0 => spLIotaW z one 0 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spL1 => spLIotaW z one 1 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spL2 => spLIotaW z one 2 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spL3 => spLIotaW z one 3 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spL4 => spLIotaW z one 4 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spL5 => spLIotaW z one 5 dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io
  | .spEnd => pure dC.cl.value
  | .spOut => pure dC.cst
  | .link => pure z

theorem hs_startRG {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) :
    ∀ (r : Ride.Rider) (dC : RStC) (d : RideP.RSt), RStRep M dC d →
      Hs c M (startRG z one r dC) fun o ↦ ev2 M o = RideP.drvStart r d := by
  rintro r dC d ⟨rfl, hw⟩
  have hz := ev2_zero (M := M) hz0
  have hL : ∀ step, step < 6 → Hs c M (spLIotaW z one step dC.cl.point dC.cl.w >>= fun io ↦ g2Add dC.cl.value io)
      fun o ↦ ev2 M o = ev2 M dC.cl.value + Lvm6.KB.iotaSB 12 step (claimV M dC.cl) := fun step hs ↦
    hs_bind (hs_spLIotaW hz0 hone0 step hs dC.cl hw) fun io hio ↦ hs_mono (hs2_add _ _) fun o ho ↦ by
      rw [ho, hio]
  cases r with
  | zc => exact hs_pure hz
  | wire =>
    refine hs_bind (hs2_mul _ _ _) fun γ2 h1 ↦ hs_bind (hs2_mul _ _ _) fun t1 h2 ↦
      hs_mono (hs2_mul _ _ _) fun o h3 ↦ ?_
    rw [h3, h2, h1, hz, ev2_getDz (l := dC.abc) rfl hz 0, ev2_getDz (l := dC.abc) rfl hz 1,
      ev2_getDz (l := dC.abc) rfl hz 2]
    simp only [RideP.drvStart, Ty.wBatchE, RStV]
    ring
  | spL0 => exact hL 0 (by norm_num)
  | spL1 => exact hL 1 (by norm_num)
  | spL2 => exact hL 2 (by norm_num)
  | spL3 => exact hL 3 (by norm_num)
  | spL4 => exact hL 4 (by norm_num)
  | spL5 => exact hL 5 (by norm_num)
  | spEnd => exact hs_pure rfl
  | spOut => exact hs_pure rfl
  | link => exact hs_pure hz

end Lvm6.QR
