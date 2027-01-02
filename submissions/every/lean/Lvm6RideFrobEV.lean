/-
  Stage 2D (`EV-HPQ2 + FROB6`): Complete soundness, schedule-following, no-commit, multiaffinity,
  certificate chain (`PhasesF`, `prog6F`, `PhaseSpecsF`, `spec6F`, `spec6GF`, `kcertAsmGFT`,
  `sound_asmGFT`, `goodL6FT`, `F6FT`, `VSasmFT`, `refines6_asmFT`), and message format (`fmtFEV`)
  for the deployed EV10 phases (`phasesFEV inst`):
  * `commit`: `(V.phasesW inst).commit`
  * `ride`: `rideProgSEV inst` (host tree + riders with `spEndFrobDrv` + `treeEndFrob6` + `frobEnd6`,
    all BEFORE `.B` at `ncard ≤ 1`!)
  * `ring`: `Lvm6.AsmFrob6.batchOnly6S` (`[.B, .G sh.gRing]` AFTER `.B` at `ncard ≤ L₀`!)
  * `whir`: `Lvm6.whirAt Lvm6.Whir.PQ.TermP1.whirPPQ2` (3-level H-PQ2 R=8 opening!)
-/
import Lvm6RideStmt
import Lvm6RideCert
import Lvm6RideChainT
import Lvm6FmtR
import Lvm6QRideFrob6
import Lvm6AsmFrob6
import Lvm6WhirPQ2Iface
import Lvm6PQ2Params17
import SmallCapsDerive2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## Part 1. FROB6 Driver, Invariant, Tree+Riders+`frobEnd6` Middle Phase -/

namespace Lvm6.K.RideP.EV

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.KG (SpongeLink ksMsg ksSplitN)
open Lvm.E2V Lvm.E2T Lvm6.KPack Lvm6.K.RideP Lvm6.AsmFrob6 Lvm6.QRideFrob6 Lvm6.QK Lvm6.QK.En.Frob6 Lvm6.FrobK Lvm6.QC.Frob6
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-- **EV10 driver end program**: identical to `drvEnd` on 10/11 riders; on `.spEnd` runs
`spEndFrobDrv` (reading 1 scalar `v_sp` instead of 64 slices) and stores `om ++ [v]` (length 65)
in `d.en.s`. -/
noncomputable def drvEndEV (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    Ride.Rider → List E2 → RSt → VerifierProgram (E2 × RSt)
  | .spEnd, pt, d =>
      spEndFrobDrv d.cl pt >>= fun ed ↦
        pure (ed.1, { d with en := ⟨ed.2.ϱ, ed.2.pt, ed.2.om ++ [ed.2.v]⟩ })
  | r, pt, d => drvEnd Ti pw acc r pt d

/-- **EV10 rider driver** (`Driver RSt`): same preamble and starts as `drv`, FROB6 `.spEnd`. -/
noncomputable def drvEV (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) : Driver RSt where
  pre := drvPre
  start := drvStart
  endP := drvEndEV Ti pw acc

/-- Forward state invariant for `drvEV`: identical to `Key`, except `.spEnd` writes `d.en.s` of length 65. -/
def KeyEV (lg : List LogE) (d : RSt) : Prop :=
  ((false, Ride.Rider.zc) ∈ lg → d.rx.length = Lvm.Typed.xVars) ∧
  ((false, Ride.Rider.wire) ∈ lg → d.ry.length = Lvm.Typed.yVars ∧ d.rv.length = 4) ∧
  ((false, Ride.Rider.spOut) ∈ lg → d.ϱm.length = 8) ∧
  ((false, Ride.Rider.spEnd) ∈ lg → d.en.ϱ.length = 8 ∧ d.en.pt.length = hS + 8 ∧ d.en.s.length = 65) ∧
  ((false, Ride.Rider.link) ∈ lg → d.lpt.length = hS)

def SIrEV (lg : List LogE) (d : RSt) : Prop := Sh0 d ∧ KeyEV lg d

theorem keyEV_true {r : Ride.Rider} {lg : List LogE} {d : RSt} (h : KeyEV lg d) :
    KeyEV ((true, r) :: lg) d :=
  ⟨fun h' ↦ h.1 (mem_of_true_cons h'), fun h' ↦ h.2.1 (mem_of_true_cons h'),
    fun h' ↦ h.2.2.1 (mem_of_true_cons h'), fun h' ↦ h.2.2.2.1 (mem_of_true_cons h'),
    fun h' ↦ h.2.2.2.2 (mem_of_true_cons h')⟩

section DI
variable {β : Type} (Ti : Ty.TInst6) (W : WitR β)

/-- Terminal rider output relation for `drvEV`: on `.spEnd`, holds the single `FROB6` `BitClaim`. -/
def OutEV : Ride.Rider → RSt → β → Prop
  | .wire, d, q => RegsZ Ti (W.z q) d.ry d.rv
  | .spEnd, d, q =>
      (sliceB d.en.pt (fun z ↦ d.en.s.getD z 0) (d.en.s.getD 64 0)).Holds (hS + 8) (W.qk q)
  | .spOut, d, q => stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout
  | .link, d, q => KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals
  | _, _, _ => True

def DIrEV (lg : List LogE) (d : RSt) (q : β) : Prop :=
  Good lg ∧ Tied W d q ∧ (∀ r, (false, r) ∈ lg → OutEV Ti W r d q) ∧
    ∀ r, (true, r) ∉ lg → (∀ a ∈ ancestors r, (false, a) ∈ lg) → drvStart r d = FrR Ti W r d [] q

def DIaEV (acc : List E2 × E2) (lg : List LogE) (d : RSt) (q : β) : Prop :=
  DIrEV Ti W lg d q ∧ AccC Ti acc lg

theorem di_endEV (r : Ride.Rider) {lg : List LogE} {d d' : RSt} {q : β}
    (hkeep : ∀ r', ¬ DepP r' r → FrR Ti W r' d' = FrR Ti W r' d)
    (hstart : ∀ r', ¬ DepP r' r → drvStart r' d' = drvStart r' d)
    (hout : ∀ r', r' ≠ r → OutEV Ti W r' d' q → OutEV Ti W r' d q) (htied : Tied W d' q → Tied W d q)
    (h : DIrEV Ti W ((false, r) :: lg) d' q) : DIrEV Ti W lg d q := by
  obtain ⟨hg, ht, ho, hp⟩ := h
  have hjr : (true, r) ∈ lg := hg.2.2.1 rfl
  refine ⟨hg.1, htied ht, fun r' hr' ↦ ?_, fun r' hn ha ↦ ?_⟩
  · have hne : r' ≠ r := fun e ↦ hg.2.1 (e ▸ hr')
    exact hout r' hne (ho r' (List.mem_cons_of_mem _ hr'))
  · have hnd : ¬ DepP r' r := by
      unfold DepP
      rintro (e | hr | hr)
      · exact hn (e ▸ hjr)
      · exact hg.2.1 (ha r hr)
      · exact hn (good_false_true hg.1 (good_true_anc hg.1 hjr r' hr))
    have := hp r' (fun hm ↦ hn (by simpa using hm)) (fun a h ↦ List.mem_cons_of_mem _ (ha a h))
    rw [hstart r' hnd, hkeep r' hnd] at this
    exact this

theorem di_nextEV {r r'' : Ride.Rider} {lg : List LogE} {d' : RSt} {q : β}
    (h : DIrEV Ti W ((false, r) :: lg) d' q) (hr : r ∈ ancestors r'')
    (ha : ∀ a ∈ ancestors r'', a ≠ r → (false, a) ∈ lg) :
    drvStart r'' d' = FrR Ti W r'' d' [] q := by
  refine h.2.2.2 r'' (fun hm ↦ ?_) (fun a hA ↦ ?_)
  · have hm' : (true, r'') ∈ lg := by simpa using hm
    exact h.1.2.1 (good_true_anc h.1.1 hm' r hr)
  · by_cases e : a = r
    · subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ha a hA e)

theorem joinOKaEV (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    JoinOKD (drvEV Ti pw acc) (FrR Ti W) (DIaEV Ti W acc) SIrEV := by
  refine ⟨fun r lg d q hs ⟨hd, ha⟩ ↦ ⟨⟨hd.1.1, hd.2.1, fun r' h ↦ hd.2.2.1 r' (List.mem_cons_of_mem _ h),
    fun r' hn ha' ↦ ?_⟩, fun hlg ↦ ha (fun hm ↦ hlg (mem_of_true_cons hm))⟩,
    fun r lg d h ↦ ⟨h.1, keyEV_true h.2⟩⟩
  by_cases e : r' = r
  · subst e; exact hs
  · exact hd.2.2.2 r' (fun hm ↦ (List.mem_cons.1 hm).elim (fun h' ↦ e (congrArg Prod.snd h')) hn)
      (fun a h ↦ List.mem_cons_of_mem _ (ha' a h))

private theorem outEV_keep_zc (q : β) (d : RSt) (pt v : List E2) (γ : E2) (r' : Ride.Rider)
    (hne : r' ≠ .zc) : OutEV Ti W r' { d with rx := pt, abc := v, γ := γ } q → OutEV Ti W r' d q := by
  cases r' <;> intro h <;> first | exact absurd rfl hne | exact h

private theorem outEV_keep_wire (q : β) (d : RSt) (pt vs rv : List E2) (r' : Ride.Rider)
    (hne : r' ≠ .wire) : OutEV Ti W r' { d with ry := pt, vs := vs, rv := rv } q → OutEV Ti W r' d q := by
  cases r' <;> intro h <;> first | exact absurd rfl hne | exact h

private theorem outEV_keep_spL (q : β) (d : RSt) (c : KClaim E2) (r' : Ride.Rider) :
    OutEV Ti W r' { d with cl := c } q → OutEV Ti W r' d q := by
  cases r' <;> exact id

private theorem outEV_keep_spEnd (q : β) (d : RSt) (en : EndOut) (r' : Ride.Rider)
    (hne : r' ≠ .spEnd) : OutEV Ti W r' { d with en := en } q → OutEV Ti W r' d q := by
  cases r' <;> intro h <;> first | exact absurd rfl hne | exact h

private theorem outEV_keep_spOut (q : β) (d : RSt) (pt : List E2) (cout : E2) (r' : Ride.Rider)
    (hne : r' ≠ .spOut) : OutEV Ti W r' { d with ϱm := pt, cout := cout } q → OutEV Ti W r' d q := by
  cases r' <;> intro h <;> first | exact absurd rfl hne | exact h

private theorem outEV_keep_link (q : β) (d : RSt) (pt vals : List E2) (lfin : E2) (r' : Ride.Rider)
    (hne : r' ≠ .link) : OutEV Ti W r' { d with lpt := pt, lfin := lfin, vals := vals } q → OutEV Ti W r' d q := by
  cases r' <;> intro h <;> first | exact absurd rfl hne | exact h

private theorem start_keep_spEndEV (d : RSt) (en : EndOut) :
    ∀ r', ¬ DepP r' .spEnd → drvStart r' { d with en := en } = drvStart r' d := by
  intro r' _; cases r' <;> rfl

private theorem keep_spEndEV (d : RSt) (en : EndOut) :
    ∀ r', ¬ DepP r' .spEnd → FrR Ti W r' { d with en := en } = FrR Ti W r' d := by
  intro r' _; cases r' <;> rfl

theorem di_finalEV (lg : List LogE) (hg : Good lg) (hall : ∀ r : Ride.Rider, (true, r) ∈ lg)
    {d : RSt} {q : β} (ht : Tied W d q)
    (hw : RegsZ Ti (W.z q) d.ry d.rv)
    (hsE : (sliceB d.en.pt (fun z ↦ d.en.s.getD z 0) (d.en.s.getD 64 0)).Holds (hS + 8) (W.qk q))
    (hsO : stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout)
    (hlk : KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals) :
    DIrEV Ti W lg d q := by
  refine ⟨hg, ht, fun r _ ↦ ?_, fun r hn _ ↦ absurd (hall r) hn⟩
  cases r
  exacts [trivial, hw, trivial, trivial, trivial, trivial, trivial, trivial, hsE, hsO, hlk]

theorem di_finalAEV {kd : ℕ → Ride.LKind} {P : List Ride.Stretch} (hR : RideOKK kd P)
    (acc : List E2 × E2) {d : RSt} {q : β} (ht : Tied W d q)
    (hw : RegsZ Ti (W.z q) d.ry d.rv)
    (hsE : (sliceB d.en.pt (fun z ↦ d.en.s.getD z 0) (d.en.s.getD 64 0)).Holds (hS + 8) (W.qk q))
    (hsO : stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout)
    (hlk : KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals) :
    DIaEV Ti W acc (lg0K kd P 24) d q :=
  ⟨di_finalEV Ti W _ hR.good (fun r ↦ (hR.all r (by cases r <;> simp)).1) ht hw hsE hsO hlk,
    fun hn ↦ absurd (hR.all .wire (by simp)).2 hn⟩

open Classical in
/-- **`EndOKD` for `drvEV`**: 10/11 riders reuse `Lvm6RideEnds`/`Lvm6RideEnds2`/`Lvm6RideStmt`;
`.spEnd` uses `Lvm6.QRideFrob6.spEndEndFrob_spec`. -/
theorem endOKaEV [Finite β] {C : List Ev → Set β} (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (hacc : acc.1.length = Ty.phiVarsE)
    (hz : MleZOk Ti pw W) (hWI : ∀ q, W.I q = inState hS (W.qk q)) :
    EndOKD (drvEV Ti pw acc) C (FrR Ti W) (DIaEV Ti W acc) SIrEV DepP εS 0 := by
  intro r lg pt d Wf μ c R hpt hsi
  obtain ⟨⟨hτ, hr, hv, hsl, hk, hcl⟩, hK⟩ := hsi
  have hacc_ne : ∀ {r' : Ride.Rider}, r' ≠ .wire → AccC Ti acc ((false, r') :: lg) → AccC Ti acc lg :=
    fun hne ha hn ↦ ha fun hm ↦ (List.mem_cons.1 hm).elim (fun e ↦ hne (congrArg Prod.snd e).symm) hn
  cases r with
  | zc =>
    refine ⟨(zcEnd_spec hst hcard Ti hTi pw acc W d hτ pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨v, γ, he⟩, hd⟩
    dsimp only at he hd ⊢; subst he
    refine ⟨⟨keep_zc Ti W d pt v γ, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun _ ↦ hpt, fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .zc (keep_zc Ti W d pt v γ)
        (start_keep_zc d pt v γ) (outEV_keep_zc Ti W q d pt v γ) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    exact di_nextEV Ti W hdi (r'' := .wire) (by decide) (fun a hA hne ↦ absurd (anc_wire a hA) hne)
  | wire =>
    by_cases hng : Good ((false, .wire) :: lg)
    · have hrx : d.rx.length = Lvm.Typed.xVars :=
        hK.1 (good_true_anc hng.1 (hng.2.2.1 rfl) .zc (by decide))
      refine ⟨(wireEndA_spec hst Ti pw acc hacc W hz d hrx pt hpt Wf μ c
        (fun q ↦ DIaEV Ti W acc lg d q ∧ R q) (fun q ↦ DIrEV Ti W lg d q ∧ R q)
        (fun hok q ⟨hdi, hR⟩ ↦ ⟨⟨hdi, fun _ ↦ hok⟩, hR⟩)).mono (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨⟨vs, rv, hrv, he⟩, hd⟩
      dsimp only at he hd ⊢; subst he
      refine ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        hd.mono fun q ⟨h1, ⟨hdi, _⟩, hR⟩ ↦ ⟨h1, hdi.2.2.1 .wire List.mem_cons_self,
          di_endEV Ti W .wire (keep_wire Ti W d pt vs rv) (start_keep_wire d pt vs rv)
            (outEV_keep_wire Ti W q d pt vs rv) (fun h ↦ h) hdi, hR⟩⟩
    · refine ⟨(wireAny_spec hst Ti pw acc d pt μ c (fun q ↦ c = Wf q + μ * FrR Ti W .wire d pt q ∧
        DIaEV Ti W acc lg d q ∧ R q)).mono (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨vs, rv, hrv, he⟩
      dsimp only at he ⊢; subst he
      exact ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        fun q _ hq ↦ hng hq.2.1.1.1⟩
  | spL0 =>
    refine ⟨(spLEnd_spec hst hcard W 0 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL0 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL0 (keep_spL Ti W .spL0 (by simp) d cl)
        (start_keep_spL .spL0 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spL1) (by decide) (fun a hA hne ↦ absurd (anc_spL1 a hA) hne)
    rw [show FrR Ti W .spL1 = FrSpL W 1 from rfl, frSpL_nil W 1 { d with cl := cl } hcl' q] at hs
    exact claimTrue_of_start (W.I q) 0 (by norm_num) _ hcl' hs
  | spL1 =>
    refine ⟨(spLEnd_spec hst hcard W 1 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL1 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL1 (keep_spL Ti W .spL1 (by simp) d cl)
        (start_keep_spL .spL1 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spL2) (by decide) (fun a hA hne ↦
      good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL2 a hA hne))
    rw [show FrR Ti W .spL2 = FrSpL W 2 from rfl, frSpL_nil W 2 { d with cl := cl } hcl' q] at hs
    exact claimTrue_of_start (W.I q) 1 (by norm_num) _ hcl' hs
  | spL2 =>
    refine ⟨(spLEnd_spec hst hcard W 2 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL2 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL2 (keep_spL Ti W .spL2 (by simp) d cl)
        (start_keep_spL .spL2 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spL3) (by decide) (fun a hA hne ↦
      good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL3 a hA hne))
    rw [show FrR Ti W .spL3 = FrSpL W 3 from rfl, frSpL_nil W 3 { d with cl := cl } hcl' q] at hs
    exact claimTrue_of_start (W.I q) 2 (by norm_num) _ hcl' hs
  | spL3 =>
    refine ⟨(spLEnd_spec hst hcard W 3 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL3 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL3 (keep_spL Ti W .spL3 (by simp) d cl)
        (start_keep_spL .spL3 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spL4) (by decide) (fun a hA hne ↦
      good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL4 a hA hne))
    rw [show FrR Ti W .spL4 = FrSpL W 4 from rfl, frSpL_nil W 4 { d with cl := cl } hcl' q] at hs
    exact claimTrue_of_start (W.I q) 3 (by norm_num) _ hcl' hs
  | spL4 =>
    refine ⟨(spLEnd_spec hst hcard W 4 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL4 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL4 (keep_spL Ti W .spL4 (by simp) d cl)
        (start_keep_spL .spL4 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spL5) (by decide) (fun a hA hne ↦
      good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL5 a hA hne))
    rw [show FrR Ti W .spL5 = FrSpL W 5 from rfl, frSpL_nil W 5 { d with cl := cl } hcl' q] at hs
    exact claimTrue_of_start (W.I q) 4 (by norm_num) _ hcl' hs
  | spL5 =>
    refine ⟨(spLEnd_spec hst hcard W 5 d hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢; subst he
    refine ⟨⟨keep_spL Ti W .spL5 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_, ⟨di_endEV Ti W .spL5 (keep_spL Ti W .spL5 (by simp) d cl)
        (start_keep_spL .spL5 (by simp) d cl) (fun r' _ h ↦ outEV_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi,
        hacc_ne (by decide) ha⟩, hR⟩⟩
    have hs := di_nextEV Ti W hdi (r'' := .spEnd) (by decide) (fun a hA hne ↦
      good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spEnd a hA hne))
    rw [show FrR Ti W .spEnd = FrSpEnd W from rfl] at hs
    exact claimTrue_of_spEnd (W.I q) (W.qk q) (hWI q) _ hcl' hs
  | spEnd =>
    refine ⟨Spec.congr (p := (spEndFrobDrv d.cl pt >>= fun ed ↦ pure (c + μ * ed.1, ed.2)) >>= fun res ↦
        pure (res.1, { d with en := ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩ }))
      (by simp only [drvEV, drvEndEV, bind_assoc, pure_bind]) <|
      ((spEndEndFrob_spec hst W d.cl hcl pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).bind' fun res ↦
        (Spec.ret (Post := fun (p : E2 × RSt) hist ↦
            ((∀ r', ¬ DepP r' .spEnd → FrR Ti W r' p.2 = FrR Ti W r' d) ∧ SIrEV ((false, .spEnd) :: lg) p.2) ∧
            Doomed C (fun q ↦ p.1 = Wf q ∧ DIaEV Ti W acc ((false, .spEnd) :: lg) p.2 q ∧ R q) hist)
          (res.1, { d with en := ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩ })).mono
          (fun _ ⟨hϱ, hpt', homLen, hd⟩ ↦ ⟨⟨keep_spEndEV Ti W d _,
            ⟨hτ, hr, hv, hsl, hk, hcl⟩,
            fun h ↦ hK.1 (mem_of_false_cons h (by decide)),
            fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
            fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
            fun _ ↦ ⟨by rw [hϱ]; exact hpt, by
              have hpt8 : pt.length = 8 := hpt
              rw [hpt', List.length_append, List.length_take, hcl.1, hpt8]; omega,
              by simp [homLen]⟩,
            fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
            hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, ?_,
              ⟨di_endEV Ti W .spEnd
                (keep_spEndEV Ti W d ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩)
                (start_keep_spEndEV d ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩)
                (outEV_keep_spEnd Ti W q d ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩)
                (fun h ↦ h) hdi,
               hacc_ne (by decide) ha⟩, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)⟩
    have hsp := hdi.2.2.1 .spEnd List.mem_cons_self
    dsimp only [OutEV] at hsp
    have hv64 : (res.2.om ++ [res.2.v]).getD 64 0 = res.2.v := by
      simp [List.getD_eq_getElem?_getD, homLen]
    rw [sliceB_holds_iff] at hsp ⊢
    rw [hv64] at hsp
    refine Eq.trans ?_ hsp
    refine sum_congr rfl fun z hz ↦ ?_
    have hz64 : z < 64 := mem_range.1 hz
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : z < res.2.om.length)]
  | spOut =>
    refine ⟨(spOutEnd_spec hst Ti pw acc W d hr pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cout, he⟩, hd⟩
    dsimp only at he hd ⊢; subst he
    refine ⟨⟨keep_spOut Ti W d pt cout, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun _ ↦ hpt, fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, hdi.2.2.1 .spOut List.mem_cons_self,
        ⟨di_endEV Ti W .spOut (keep_spOut Ti W d pt cout) (start_keep_spOut d pt cout)
          (outEV_keep_spOut Ti W q d pt cout) (fun h ↦ h) hdi,
          hacc_ne (by decide) ha⟩, hR⟩⟩
  | link =>
    refine ⟨(linkEnd_spec hst Ti pw acc W d hk pt hpt Wf μ c (fun q ↦ DIaEV Ti W acc lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨vals, he⟩, hd⟩
    dsimp only at he hd ⊢; subst he
    refine ⟨⟨keep_link Ti W d pt vals _, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun _ ↦ hpt⟩,
      hd.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦ ⟨h1, hdi.2.2.1 .link List.mem_cons_self,
        ⟨di_endEV Ti W .link (keep_link Ti W d pt vals _) (start_keep_link d pt vals _)
          (outEV_keep_link Ti W q d pt vals _) (fun h ↦ h) hdi,
          hacc_ne (by decide) ha⟩, hR⟩⟩

/-- Preamble spec for `drvEV` (empty log: `DIrEV [] = DIr []` and `SIrEV [] = SIr []`). -/
noncomputable def preSpecAEV [Finite β] {C : List Ev → Set β} (acc : List E2 × E2) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (hWI : ∀ q, W.I q = inState hS (W.qk q))
    (hWc : ∀ q, W.col q = W.qk q) (X : β → Prop) :
    Spec drvPre (Doomed C (fun q ↦ X q ∧ (GRide Ti W q ∧ Ty.AccOkE Ti acc)))
      (fun d h ↦ SIrEV [] d ∧ Doomed C (fun q ↦ X q ∧ DIaEV Ti W acc [] d q) h) εS 0 0 :=
  (preSpecA Ti W acc hst hcard hWI hWc X).mono
    (fun _ h ↦ h)
    (fun d _ ⟨hsi, hd⟩ ↦ ⟨⟨hsi.1, fun h ↦ by simp at h, fun h ↦ by simp at h,
      fun h ↦ by simp at h, fun h ↦ by simp at h, fun h ↦ by simp at h⟩,
      hd.mono fun q ⟨hX, hdi, ha⟩ ↦ ⟨hX, ⟨hdi.1, hdi.2.1, fun _ h ↦ by simp at h, hdi.2.2.2⟩, ha⟩⟩)
    le_rfl le_rfl le_rfl

end DI

/-! ## Part 2. `TreeOutFrob`, `treeProgRKFrob`, `rideProgEV`, `rideProgSEV` -/

/-- Tree output under `FROB6`: identical to `K.TreeOut` except `en : EndFrobOut` (no 64-slice read). -/
structure TreeOutFrob where
  δ : List K
  ρ : List E2
  dd : List E2
  u : E2
  o : List E2
  hd : TreeHeadOut
  en : EndFrobOut

def TreeOutFrob.toDummy (out : TreeOutFrob) : K.TreeOut :=
  ⟨out.δ, out.ρ, out.dd, out.u, out.o, out.hd, ⟨[], [], []⟩⟩

def TreeShapeFrob (κ : ℕ) (out : TreeOutFrob) : Prop :=
  out.δ.length = 4 ∧ out.ρ.length = κ - 1 ∧ out.dd.length = 8 ∧ out.o.length = 25 ∧
    out.hd.lanes.length = 5 ∧ ClaimShapeF (κ - 5) out.hd.claim ∧
    out.en.ϱ.length = 8 ∧ out.en.pt.length = κ + 4 ∧ out.en.om.length = 64

/-- Tree column claims (`12` claims, independent of `en`). -/
def treeClaimsFrob (κ : ℕ) (h : RecursionFast.Digest) (out : TreeOutFrob) : List Lvm6.StackClaim6 :=
  (K.treeColsS κ h out.toDummy).map fun c ↦ (fun pt ↦ eqPt c.1 pt, c.2)

/-- Tree bit-claim (`22` variables on the stack). -/
def treeBitClaim (out : TreeOutFrob) : BitClaim :=
  ⟨out.en.pt, out.en.om, out.en.v⟩

/-- Sponge bit-claim on the `22`-variable stack (`pt ++ bitsF 2 2`). -/
def spBitClaim (d : RSt) : BitClaim :=
  ⟨d.en.pt ++ bitsF 2 2, d.en.s.take 64, d.en.s.getD 64 0⟩

/-- Sponge stacked claims (`30` claims, independent of `d.en`). -/
def spClaimsEV (d : RSt) : List Lvm6.StackClaim6 :=
  (SP.spS (spOutOf d) (linkOf d)).claims

/-- **Tree phase hosting riders under `FROB6`**: same 24 layers as `treeProgRK`, ending with `treeEndFrob6`. -/
noncomputable def treeProgRKFrob {σ : Type} (kd : ℕ → Ride.LKind) (D : Driver σ)
    (P : List Ride.Stretch) (κ : ℕ) : VerifierProgram (TreeOutFrob × σ) :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  let output := oLow u dd ++ o'
  gPoint gSeg 4 >>= fun lanes ↦
  D.pre >>= fun d₀ ↦
  layersRK kd D P κ (List.range 24) (firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) output) ⟨d₀, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r ↦
  treeEndFrob6 κ r.1 >>= fun en ↦
  pure (⟨δ, ρ, dd, u, output, ⟨lanes, r.1⟩, en⟩, r.2.d)

open RecursionFast in
open Classical in
/-- **Tree + riders soundness under `FROB6`** (calls `headSpecRK` + `treeEndFrob6_spec`). -/
noncomputable def treeSpecRKFrob {σ β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Lvm6.Stack) (h : Digest) (R G : β → Prop)
    (Pp : ℕ) (h21 : Pp ≤ 21) (D : Driver σ) (kd : ℕ → Ride.LKind) (h0 : kd 0 = .K)
    (P : List Ride.Stretch) (hP : ∀ L < 24, LayerOKpK kd P L) (h24 : inflightAt P 23 = [])
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) (SI : List LogE → σ → Prop)
    (hE : EndOKD D C Fr DI SI DepP εS 0) (hJ : JoinOKD D Fr DI SI)
    (hPre : ∀ X : β → Prop, Nonempty (Spec D.pre (Doomed C (fun q ↦ X q ∧ G q))
      (fun d h ↦ SI [] d ∧ Doomed C (fun q ↦ X q ∧ DI [] d q) h) εS 0 0)) :
    Spec (treeProgRKFrob kd D P (Pp + 5)) (Doomed C (fun q ↦ TreeOkG (Pp + 5) (stk q) h ∧ G q ∧ R q))
      (fun o hist ↦ (TreeShapeFrob (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
        Doomed C (fun q ↦ ((∀ c ∈ K.treeCols (Pp + 5) h o.1.toDummy, K.ColTrue (Pp + 5 + 4) (stk q) c) ∧
          (treeBitClaim o.1).Holds (Pp + 5 + 4) (stk q)) ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist) εS 0 0 :=
  Spec.congr (by simp only [treeProgRKFrob, show Pp + 5 - 2 = Pp + 3 from by omega]) <|
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG (Pp + 5) (stk q) h ∧ G q ∧ R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (Pp + 3)
      (AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := Pp + 4) stk h (fun q ↦ G q ∧ R q) δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N := Pp + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = Pp + 4 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ q)
      (fun u q ↦ AliveU (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := Pp + 4) (by norm_num) stk h (fun q ↦ G q ∧ R q) δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  (headSpecRK (T := 0) hst hcard
      (fun q ↦ WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) G
      (fun q ↦ inTree (Pp + 5) (stk q)) Pp (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) D kd h0 P hP Fr hFr DI hE hJ hPre
      (fun lanes r ↦ treeEndFrob6 (Pp + 5) r.1 >>= fun en ↦
        pure ((⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOutFrob), r.2.d))
      (Q := fun o hist ↦ (TreeShapeFrob (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
        Doomed C (fun q ↦ ((∀ c ∈ K.treeCols (Pp + 5) h o.1.toDummy, K.ColTrue (Pp + 5 + 4) (stk q) c) ∧
          (treeBitClaim o.1).Holds (Pp + 5 + 4) (stk q)) ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist)
      (fun lanes r hl ↦
        if hcs : ClaimShapeF Pp r.1 ∧ SI (lg0K kd P 24) r.2.d then
        ((treeEndFrob6_spec hst hcard (fun q ↦ (WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) ∧
            DI (lg0K kd P 24) r.2.d q) stk Pp r.1 hcs.1).mono
          (fun _ hp ↦ hp.2.mono fun q ⟨hct, hR', hdi⟩ ↦
            ⟨hct, hdi, fun r' hr' ↦ absurd hr' (by rw [hl0, h24]; simp), hR'⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl (zero_le)).bind' fun en ↦
        (Spec.ret (Post := fun (o : TreeOutFrob × σ) hist ↦ (TreeShapeFrob (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
            Doomed C (fun q ↦ ((∀ c ∈ K.treeCols (Pp + 5) h o.1.toDummy, K.ColTrue (Pp + 5 + 4) (stk q) c) ∧
              (treeBitClaim o.1).Holds (Pp + 5 + 4) (stk q)) ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist)
          ((⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOutFrob), r.2.d)).mono
          (fun _ hd' ↦ ⟨⟨⟨hδ, by simp [hρ], hdd, by simp [oLow, ho'], hl, by simpa using hcs.1, hd'.1,
              hd'.2.1, hd'.2.2.1⟩, hcs.2⟩,
            Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols, hbc⟩, hdi, hR⟩ ↦ by
              obtain ⟨hW, hroot⟩ := treeCols_inv (N := Pp + 4)
                (out := (⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOutFrob).toDummy) hcols
              have hbc' : (sliceB en.pt (fun z ↦ en.om.getD z 0) en.v).Holds (Pp + 5 + 4) (stk q) := by
                rw [sliceB_holds_iff]; exact hbc
              exact ⟨hbc', ⟨hW, hroot, hR⟩, hdi⟩⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hp ↦ hcs ⟨hp.1.1, hp.1.2.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hG, hW, hroot, hR⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := hout m hm
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hG, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Sponge `BitClaim` on the `22`-variable stack (`pt ++ bitsF 2 2`) iff `sliceB` on `spOf q` (`20` vars). -/
theorem spBitClaim_holds_iff {d : RSt} (hpt : d.en.pt.length = hS + 8) (q : Lvm6.Stack) :
    (spBitClaim d).Holds 22 q ↔
      (sliceB d.en.pt (fun z ↦ d.en.s.getD z 0) (d.en.s.getD 64 0)).Holds (hS + 8) (SP.spOf q) := by
  rw [BitClaim.Holds, sliceB_holds_iff]
  dsimp only [spBitClaim]
  have hlen : (d.en.pt ++ bitsF 2 2).length = 22 := by simp [hpt, hS]
  have hsum : ∀ z < 64,
      (∑ x : Fin (2 ^ 22), eqPt (d.en.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) z) =
      ∑ x : Fin (2 ^ (hS + 8)), eqPt d.en.pt (boolPt (hS + 8) x) * bitE (SP.spOf q x) z := fun z _ ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt (d.en.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) z),
      Fin.sum_univ_eq_sum_range (fun x ↦ eqPt d.en.pt (boolPt (hS + 8) x) * bitE (SP.spOf q x) z)]
    have h1 : ∀ x ∈ range (2 ^ 22), eqPt (d.en.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) z =
        eqAtF (d.en.pt ++ bitsF 2 2) x * bitE (q x) z := fun x _ ↦ by rw [SP.eqPtN hlen]
    have h2 : ∀ x ∈ range (2 ^ (hS + 8)), eqPt d.en.pt (boolPt (hS + 8) x) * bitE (SP.spOf q x) z =
        eqAtF d.en.pt x * bitE (q (x + 2 ^ (hS + 8) * 2)) z := fun x _ ↦ by
      rw [SP.eqPtN hpt]; rfl
    rw [sum_congr rfl h1, sum_congr rfl h2]
    exact SP.sum_block (h := hS + 8) (k := 2) (o := 2) hpt (by norm_num) (fun n ↦ bitE (q n) z)
  refine Iff.of_eq (congrArg (· = d.en.s.getD 64 0) ?_)
  refine sum_congr rfl fun z hz ↦ ?_
  have hz64 : z < 64 := mem_range.1 hz
  rw [hsum z hz64]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hz64]

/-- Extract the 30 sponge stacked claims' relations from `∀ c ∈ spClaimsEV d, c.Holds 22 q`
(same as `SP.claims_of_holds` without needing the old 64-slice `SlicesTrue6`). -/
theorem spClaimsEV_of_holds {d : RSt} (hr : d.r.length = hS) (hϱ : d.ϱm.length = 8)
    (hlpt : d.lpt.length = hS) {q : Lvm6.Stack} (hC : ∀ c ∈ spClaimsEV d, c.Holds 22 q) :
    KsClaimsE2 hS 10 (SP.spOf q) (fun x l ↦ SP.yOf q l x) (SP.mOf q) (SP.xOf q)
        (d.kchal.drop hS) d.lpt d.vals ∧
      stepMleK (hS + 8) (d.r ++ d.ϱm) (SP.spOf q) = d.cout ∧
      ∀ l < 25, stepMleK hS d.r (fun x ↦ SP.yOf q l x) = d.v.getD l 0 := by
  have hpt : (d.r ++ d.ϱm).length = hS + 8 := by simp [hr, hϱ]
  have hpt22 : ((d.r ++ d.ϱm) ++ bitsF 2 2).length = 22 := by rw [List.length_append, hpt]; rfl
  have hlpt12 : (linkOf d).2.1.1.length = 12 := hlpt
  have hH_cOut : stepMleK (hS + 8) (d.r ++ d.ϱm) (SP.spOf q) = d.cout := by
    have h := SP.pt_holds (m := 22) (p := (d.r ++ d.ϱm) ++ bitsF 2 2) hpt22
      (hC (SP.cOut (spOutOf d)) List.mem_cons_self)
    rw [SP.blockN (h := hS + 8) (k := 2) (o := 2) hpt rfl (by norm_num)] at h
    exact h
  have hH_tied : ∀ l < 25, stepMleK hS d.r (fun x ↦ SP.yOf q l x) = d.v.getD l 0 := fun l hl ↦ by
    have hr22 : (d.r ++ bitsF (640 + l) 10).length = 22 := by rw [List.length_append, hr]; rfl
    have h := SP.pt_holds (m := 22) (p := d.r ++ bitsF (640 + l) 10) hr22
      (hC (SP.cTied (spOutOf d) l) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [SP.blockN (h := hS) (k := 10) (o := 640 + l) hr rfl (by norm_num; omega)] at h
    exact h
  have hmem4 : ∀ c ∈ [SP.cY (linkOf d), SP.cIn (linkOf d), SP.cM (linkOf d), SP.cX (linkOf d)],
      c.Holds 22 q := fun c hc ↦ hC c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hH_cOut, hH_tied⟩
  · have h := SP.sum_holds (range 25) (fun l ↦ eqAtF ((linkOf d).1.drop 12) l)
      (fun l ↦ (linkOf d).2.1.1 ++ bitsF (640 + l) 10) (fun l _ ↦ by rw [List.length_append, hlpt12]; rfl)
      (hmem4 (SP.cY (linkOf d)) (by simp))
    change (linkOf d).2.2.getD 0 0 = _
    rw [← h]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.1 hl
    rw [SP.blockN (m := 22) hlpt12 rfl (by norm_num; omega), SP.stepMleF_eq]
    rfl
  · have h := SP.sum_holds (range 25) (fun l ↦ eqAtF ((linkOf d).1.drop 12) l)
      (fun l ↦ (linkOf d).2.1.1 ++ bitsF (512 + l) 10) (fun l _ ↦ by rw [List.length_append, hlpt12]; rfl)
      (hmem4 (SP.cIn (linkOf d)) (by simp))
    change (linkOf d).2.2.getD 1 0 = _
    rw [← h]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.1 hl
    rw [SP.blockN (m := 22) hlpt12 rfl (by norm_num; omega), SP.stepMleF_eq]
    refine congrArg (eqAtF (d.kchal.drop 12) l * stepMleF 12 d.lpt ·) (funext fun x ↦ ?_)
    change q (x + 2 ^ 12 * (512 + l)) = q (x + 2 ^ 12 * l + 2 ^ 21)
    exact congrArg q (by omega)
  · have h := SP.sum_holds (range 17 ×ˢ range 3072)
      (fun i ↦ eqAtF ((linkOf d).1.drop 12) i.1 * eqAtF (linkOf d).2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 16 * 39) 22) (fun i _ ↦ by simp)
      (hmem4 (SP.cM (linkOf d)) (by simp))
    change (linkOf d).2.2.getD 2 0 = _
    rw [← h, Finset.sum_product, SP.ksSplit_eq]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.1 hl
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx' := mem_range.1 hx
    rw [SP.stepMleK_bits (by norm_num; omega)]
    dsimp only [linkOf, SP.mOf]; ring
  · have h := SP.sum_holds (range 17) (fun l ↦ eqAtF ((linkOf d).1.drop 12) l)
      (fun l ↦ (linkOf d).2.1.1.take 10 ++ bitsF (2464 + l) 12)
      (fun l _ ↦ by rw [List.length_append, List.length_take, hlpt12]; rfl)
      (hmem4 (SP.cX (linkOf d)) (by simp))
    change (linkOf d).2.2.getD 3 0 = _
    rw [← h]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.1 hl
    rw [SP.blockN (m := 22) (h := 10) (k := 12) (by rw [List.length_take, hlpt12]; rfl) rfl (by norm_num; omega),
      SP.stepMleF_eq]
    rfl

/-- **Deployed EV10 middle phase** (`treeProgRKFrob` + `frobEnd6`): returns `(fcl, stackedClaims)`
with ALL steps BEFORE `.B` (`ncard ≤ 1`). -/
noncomputable def rideProgEV (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (h : RecursionFast.Digest) (κ : ℕ) :
    VerifierProgram (Lvm6.StackClaim6 × List Lvm6.StackClaim6) :=
  treeProgRKFrob Ride.kdH (drvEV Ti pw acc) Ride.PH κ >>= fun r ↦
    let trB := treeBitClaim r.1
    let spB := spBitClaim r.2
    frobEnd6 trB.pt trB.om trB.v spB.pt spB.om spB.v >>= fun fo ↦
      pure (fo.2.2,
        treeClaimsFrob κ h r.1 ++
        spClaimsEV r.2 ++
        Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.ry r.2.rv))

/-- **Shape-guarded EV10 middle phase**. -/
noncomputable def rideProgSEV (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    VerifierProgram (Lvm6.StackClaim6 × List Lvm6.StackClaim6) :=
  if RideShapeOK sh then
    rideProgEV (inst x).Ti (inst x).pw (inst x).acc x.h (sh.logN + 1)
  else VerifierProgram.fail

/-- **Joint middle-phase soundness statement for `FROB6`** (returns `(fcl, stackedClaims)`). -/
def rideSpecF (mid : Lvm6.Shape → Lvm6.Hdr → VerifierProgram (Lvm6.StackClaim6 × List Lvm6.StackClaim6))
    (SGood TGood : Lvm6.Hdr → Lvm6.Stack → Prop) : Prop :=
  ∀ sh x, Lvm6.DoomSpec (mid sh x) (Lvm6.GoodAll SGood TGood sh x)
    (fun o q ↦ o.1.Holds sh.M q ∧ ∀ c ∈ o.2, c.Holds sh.M q)

set_option maxRecDepth 200000 in
private theorem shape_finalEV {d : RSt} (h : SIrEV (lg0K Ride.kdH Ride.PH 24) d) :
    d.r.length = 12 ∧ d.ϱm.length = 8 ∧ d.en.pt.length = 20 ∧ d.lpt.length = 12 := by
  obtain ⟨⟨_, hr, -, -, -, -⟩, -, -, k3, k4, k5⟩ := h
  have hm := rideOKK_PH.all
  exact ⟨hr, k3 (hm .spOut (by decide)).2, (k4 (hm .spEnd (by decide)).2).2.1, k5 (hm .link (by decide)).2⟩

set_option maxRecDepth 200000 in
open Classical in
/-- **`rideProgEV` transfers doom** from `TreeOkG ∧ SGood6 ∧ TGood6` to `fcl.Holds 22 ∧ ∀ c ∈ sts, c.Holds 22`. -/
noncomputable def rideSpecWEV (i : Ty.TyInst6) {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (stk : β → Lvm6.Stack) (h : RecursionFast.Digest) (R : β → Prop) :
    Spec (rideProgEV i.Ti i.pw i.acc h 18)
      (Doomed C (fun q ↦ (TreeOkG 18 (stk q) h ∧ SP.SGood6 (stk q) ∧ Ty.TGood6 i (stk q)) ∧ R q))
      (fun o hist ↦ Doomed C (fun q ↦ (o.1.Holds 22 (stk q) ∧ ∀ c ∈ o.2, c.Holds 22 (stk q)) ∧ R q) hist)
      εS 0 0 := by
  have hz : MleZOk i.Ti i.pw (witOf i stk) := fun q ry hry ↦ Ty.mleZ_zOfE i.Ti Ty.L6 i.pw i.ok _ _ hry
  unfold rideProgEV
  refine ((treeSpecRKFrob hst hcard stk h R
      (fun q ↦ GRide i.Ti (witOf i stk) q ∧ Ty.AccOkE i.Ti i.acc)
      13 (by norm_num) (drvEV i.Ti i.pw i.acc) Ride.kdH (by decide) Ride.PH rideOKK_PH.layers
      rideOKK_PH.last (FrR i.Ti (witOf i stk)) (hFrR i.Ti (witOf i stk))
      (DIaEV i.Ti (witOf i stk) i.acc) SIrEV
      (endOKaEV i.Ti (witOf i stk) hst hcard i.ok i.pw i.acc i.accLen hz (fun _ ↦ rfl))
      (joinOKaEV i.Ti (witOf i stk) i.pw i.acc)
      (fun X ↦ ⟨preSpecAEV i.Ti (witOf i stk) i.acc hst hcard (fun _ ↦ rfl) (fun _ ↦ rfl) X⟩)).mono
    (fun _ hd ↦ hd.mono fun q ⟨hT, ⟨hg, ha⟩, hR⟩ ↦
      ⟨⟨hT, ⟨hg.2.1.1, hg.2.1.2, hg.2.2⟩, Ty.wiringRelE_of_zeroOn _ _ i.ok.1 _ hg.1, ha⟩, hR⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  set trB := treeBitClaim o.1
  set spB := spBitClaim o.2
  set sts := treeClaimsFrob 18 h o.1 ++ spClaimsEV o.2 ++ Ty.claimsOnStack (Ty.typedClaimsE i.Ti o.2.ry o.2.rv)
  by_cases hsh : TreeShapeFrob 18 o.1 ∧ SIrEV (lg0K Ride.kdH Ride.PH 24) o.2
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hsh hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  obtain ⟨hts, hsi⟩ := hsh
  obtain ⟨hr, hϱm, hptS, hlpt⟩ := shape_finalEV hsi
  refine ((frobEnd6Spec 22 hst hcard stk (fun q ↦ (∀ c ∈ sts, c.Holds 22 (stk q)) ∧ R q) trB spB).mono
    (fun _ hp ↦ hp.2.mono fun q ⟨⟨hbcT, hbcS⟩, hsts, hR⟩ ↦ ?_)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun fo ↦
    (Spec.ret (Post := fun (out : Lvm6.StackClaim6 × List Lvm6.StackClaim6) hist ↦
        Doomed C (fun q ↦ (out.1.Holds 22 (stk q) ∧ ∀ c ∈ out.2, c.Holds 22 (stk q)) ∧ R q) hist)
      (fo.2.2, sts)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨⟨hf, hsts⟩, hR⟩ ↦ ⟨hf, hsts, hR⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  have hTcols : ∀ c ∈ K.treeCols 18 h o.1.toDummy, K.ColTrue 22 (stk q) c := fun c hc ↦ by
    have hclen : c.1.length = 22 := by
      have hts' : K.TreeShape 18 ⟨o.1.δ, o.1.ρ, o.1.dd, o.1.u, o.1.o, o.1.hd,
          ⟨List.replicate 8 0, List.replicate 22 0, List.replicate 64 0⟩⟩ :=
        ⟨hts.1, hts.2.1, hts.2.2.1, hts.2.2.2.1, hts.2.2.2.2.1, hts.2.2.2.2.2.1, by simp, by simp, by simp⟩
      exact K.treeCols_len (by norm_num) hts' h c hc
    have hmem : ((fun pt ↦ eqPt c.1 pt), c.2) ∈ sts :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc))
    have hh := hsts _ hmem
    unfold Lvm6.StackClaim6.Holds at hh
    refine ⟨hclen, ?_⟩
    rw [← hh, ← hclen]
    exact (K.stepMleK_eq_holds (stk q) c).symm
  have hSp : ∀ c ∈ spClaimsEV o.2, c.Holds 22 (stk q) := fun c hc ↦
    hsts c (List.mem_append_left _ (List.mem_append_right _ hc))
  obtain ⟨hks, hcol, htied⟩ := spClaimsEV_of_holds hr hϱm hlpt hSp
  have hTy : ∀ c ∈ Ty.claimsOnStack (Ty.typedClaimsE i.Ti o.2.ry o.2.rv), c.Holds 22 (stk q) :=
    fun c hc ↦ hsts c (List.mem_append_right _ hc)
  have hmT : ∀ c ∈ (Ty.typedClaimsE i.Ti o.2.ry o.2.rv).2, Lvm6.StackClaim6.Holds 22 c (stk q) :=
    fun c hc ↦ hTy c (List.mem_append_right _ hc)
  have hrT : ∀ c ∈ (Ty.typedClaimsE i.Ti o.2.ry o.2.rv).1, Lvm6.StackClaim6.Holds 22 (Ty.recClaim c) (stk q) :=
    fun c hc ↦ hTy _ (List.mem_append_left _ (List.mem_map_of_mem hc))
  refine ⟨⟨hTcols, hbcT⟩, di_finalAEV i.Ti (witOf i stk) rideOKK_PH i.acc htied ⟨?_, ?_, ?_, ?_⟩
    ((spBitClaim_holds_iff hptS (stk q)).mp hbcS) hcol hks, hR⟩
  · exact ((Ty.holds_comE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_main _ _).mp (hmT _ List.mem_cons_self))).symm
  · exact ((Ty.holds_sflatE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_rec _ _).mp (hrT _ List.mem_cons_self))).symm
  · exact ((Ty.holds_sigmaE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_rec _ _).mp (hrT _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm
  · exact ((Ty.holds_ksE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_main _ _).mp (hmT _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm

/-- **`rideSpecF` for `rideProgSEV`**. -/
theorem rideSpecSEV (inst : Lvm6.Hdr → Ty.TyInst6) :
    rideSpecF (rideProgSEV inst) (fun _ ↦ SP.SGood6) (fun x ↦ Ty.TGood6 (inst x)) := by
  intro sh x
  by_cases hs : RideShapeOK sh
  · have hM : sh.M = 22 := hs.2.2
    have hlog : sh.logN = 17 := by have := hs.1.1; omega
    simp only [rideProgSEV, ite_eq_left hs]
    rw [hlog, hM]
    refine Lvm6.K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨(rideSpecWEV (inst x) hst hcard stk x.h R).mono
      (fun _ hd ↦ hd.mono fun q ⟨⟨hT, hS, hTy⟩, hR⟩ ↦
        ⟨⟨by rw [hlog]; exact treeOkG_treeOkAt 17 (stk q) x.h hT, hS, hTy⟩, hR⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl⟩
  · simp only [rideProgSEV, ite_eq_right hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩

/-! ## Schedule-following, no-commit, and multiaffinity of `rideProgSEV` -/

/-- Rider end items under `FROB6`: `.spEnd` reads 1 scalar instead of 64. -/
def endItemsEV : Ride.Rider → List Lvm6.Item
  | .spEnd => [.E 1]
  | r => endItems r

def roundItemsREV (P : List Ride.Stretch) (Lh h : ℕ) : List Lvm6.Item :=
  (startsAt P Lh h).map (fun _ ↦ .G 1) ++ (rnd 3 2 ++ (endingAt P Lh h).flatMap (fun s ↦ endItemsEV s.r))

def hostItemsREV (P : List Ride.Stretch) (κ Lh : ℕ) : List Lvm6.Item :=
  [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
    ((if Lh = 0 then (List.range 8).flatMap (roundItemsREV P Lh) ++ rep 3 (rnd 3 2)
      else (List.range 11).flatMap (roundItemsREV P Lh)) ++
    ([.E (3 + (inflightAt P Lh).length)] ++ [.G 2]))))

def roundItemsRHEV (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Lh h : ℕ) : List Lvm6.Item :=
  (startsAt P Lh h).map (fun _ ↦ .G 1) ++
    (rnd (cntR kd P Lh h - 1) 2 ++ (endingAt P Lh h).flatMap (fun s ↦ endItemsEV s.r))

def hostItemsRHEV (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) : List Lvm6.Item :=
  [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
    ((List.range 9).flatMap (roundItemsRHEV kd P Lh) ++ ([.E (2 + (inflightAt P Lh).length)] ++ [.G 2]))))

def hostItemsRKEV (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) : List Lvm6.Item :=
  match kd Lh with
  | .K => hostItemsREV P κ Lh
  | .H => hostItemsRHEV kd P κ Lh

/-- Tree + riders items under `FROB6` (drops `treeEnd6`'s `[.E 64]` and swaps `.spEnd` to `[.E 1]`). -/
def treeItemsRKEV (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) (pre : List Lvm6.Item) :
    List Lvm6.Item :=
  [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++ ([.E 21] ++ ([.G 3, .D 4] ++ (pre ++
    ((List.range 24).flatMap (hostItemsRKEV kd P κ) ++ rep 8 (rnd 2 2))))))))

/-- Complete EV10 middle-phase items: `treeItemsRKEV` ++ `frobEndItems`. -/
def rideItemsEV : List Lvm6.Item :=
  treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf preE) ++ frobEndItems

section FollowEV
variable (L : List Lvm6.V.Lev)

private theorem fq_drvEndEV (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (drvEndEV Ti pw acc r pt d) (opsOf L (endItemsEV r))
  | .spEnd, pt, d => by
    unfold drvEndEV endItemsEV spEndFrobDrv
    simp only [bind_assoc, pure_bind]
    rw [QK.ops_E]
    exact QK.fq_e2Read.bind_ret fun _ _ ↦ trivial
  | .zc, pt, d => fq_drvEnd L Ti pw acc .zc pt d
  | .wire, pt, d => fq_drvEnd L Ti pw acc .wire pt d
  | .spL0, pt, d => fq_drvEnd L Ti pw acc .spL0 pt d
  | .spL1, pt, d => fq_drvEnd L Ti pw acc .spL1 pt d
  | .spL2, pt, d => fq_drvEnd L Ti pw acc .spL2 pt d
  | .spL3, pt, d => fq_drvEnd L Ti pw acc .spL3 pt d
  | .spL4, pt, d => fq_drvEnd L Ti pw acc .spL4 pt d
  | .spL5, pt, d => fq_drvEnd L Ti pw acc .spL5 pt d
  | .spOut, pt, d => fq_drvEnd L Ti pw acc .spOut pt d
  | .link, pt, d => fq_drvEnd L Ti pw acc .link pt d

private theorem fq_endsEV {σ : Type} (D : Driver σ)
    (hE : ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItemsEV r)))
    (acts : List (Ride.Rider × E2)) :
    ∀ (ss : List Ride.Stretch) (c : E2) (st : St σ),
      QK.FollowsQ (fun _ ↦ True) (ends D acts ss c st) (opsOf L (ss.flatMap fun s ↦ endItemsEV s.r))
  | [], _, _ => ⟨rfl, trivial⟩
  | s :: ss, c, st => by
    rw [List.flatMap_cons, opsOf_append]
    unfold ends
    exact QK.FollowsQ.bind (hE s.r _ _) fun ed _ ↦ fq_endsEV D hE acts ss _ _

private theorem fq_rideRoundsEV {σ : Type} (D : Driver σ)
    (hE : ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItemsEV r)))
    (P : List Ride.Stretch) (Lh : ℕ) :
    ∀ (hs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ),
      QK.FollowsQ (fun _ ↦ True) (rideRounds D P Lh hs c acts st)
        (opsOf L (hs.flatMap (roundItemsREV P Lh)))
  | [], _, _, _ => ⟨rfl, trivial⟩
  | h :: hs, c, acts, st => by
    rw [List.flatMap_cons, opsOf_append, show roundItemsREV P Lh h = (startsAt P Lh h).map (fun _ ↦ (.G 1 : Lvm6.Item)) ++
      ([.E 3] ++ ([.G 2] ++ (endingAt P Lh h).flatMap (fun s ↦ endItemsEV s.r))) from rfl, opsOf_append, opsOf_append,
      opsOf_append]
    simp only [List.append_assoc, rideRounds]
    refine QK.FollowsQ.bind (fq_joins L D st _ _ _) fun ja _ ↦ ?_
    refine QK.FollowsQ.bind (QK.fq_roundNone L 4 (by norm_num) _) fun _ _ ↦ QK.FollowsQ.bind (QK.fq_e2Sample L _ 2)
      fun _ _ ↦ QK.FollowsQ.bind (fq_endsEV L D hE _ _ _ _) fun _ _ ↦ ?_
    exact (fq_rideRoundsEV D hE P Lh hs _ _ _).bind_ret fun _ _ ↦ trivial

private theorem fq_rideRoundsNEV {σ : Type} (D : Driver σ)
    (hE : ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItemsEV r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Lh : ℕ) :
    ∀ (hs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ),
      QK.FollowsQ (fun _ ↦ True) (rideRoundsN D P Lh (cntR kd P Lh) hs c acts st)
        (opsOf L (hs.flatMap (roundItemsRHEV kd P Lh)))
  | [], _, _, _ => ⟨rfl, trivial⟩
  | h :: hs, c, acts, st => by
    rw [List.flatMap_cons, opsOf_append, show roundItemsRHEV kd P Lh h =
      (startsAt P Lh h).map (fun _ ↦ (.G 1 : Lvm6.Item)) ++ ([.E (cntR kd P Lh h - 1)] ++ ([.G 2] ++
        (endingAt P Lh h).flatMap (fun s ↦ endItemsEV s.r))) from rfl, opsOf_append, opsOf_append, opsOf_append]
    simp only [List.append_assoc, rideRoundsN]
    refine QK.FollowsQ.bind (fq_joins L D st _ _ _) fun ja _ ↦ ?_
    refine QK.FollowsQ.bind (QK.fq_roundNone L _ (two_le_cntR kd P Lh h) _) fun _ _ ↦ QK.FollowsQ.bind (QK.fq_e2Sample L _ 2)
      fun _ _ ↦ QK.FollowsQ.bind (fq_endsEV L D hE _ _ _ _) fun _ _ ↦ ?_
    exact (fq_rideRoundsNEV D hE kd P Lh hs _ _ _).bind_ret fun _ _ ↦ trivial

private theorem fq_layerRKEV {σ : Type} (D : Driver σ)
    (hE : ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItemsEV r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) (cl : KClaim E2) (st : St σ)
    (hpt : cl.point.length = κ - 4) :
    QK.FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layerRK kd D P κ Lh cl st)
      (opsOf L (hostItemsRKEV kd P κ Lh)) := by
  cases hk : kd Lh with
  | K =>
    rw [layerRK_K hk, show hostItemsRKEV kd P κ Lh = hostItemsREV P κ Lh by simp only [hostItemsRKEV, hk]]
    unfold hostItemsREV
    simp only [opsOf_append]
    unfold layerR
    refine QK.FollowsQ.bind (QK.fq_e2Reads L 47) fun _ _ ↦ QK.FollowsQ.bind (o₁ := []) (QK.fq_require _) fun _ _ ↦
      QK.FollowsQ.bind (QK.fq_e2Sample L _ 6) fun s _ ↦ ?_
    refine QK.FollowsQ.bind ((QK.fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
    have hc : ∀ rr : List E2 × E2 × List (Ride.Rider × E2) × St σ,
        QK.FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4)
          (closeR P Lh rr.2.2.1 rr.2.2.2 cl s vp.2 (rr.1, rr.2.1))
          (opsOf L [.E (3 + (inflightAt P Lh).length)] ++ opsOf L [.G 2]) := fun rr ↦
      fq_mono (fun r hr ↦ by rw [hr, hvp, hpt]) (fq_closeR L P Lh _ _ cl s vp.2 _)
    by_cases hL : Lh = 0
    · simp only [ite_eq_left hL, opsOf_append]
      refine QK.FollowsQ.bind (Q := fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4)
        (P := fun _ ↦ True) ?_ fun rr _ ↦ hc rr
      exact QK.FollowsQ.bind (fq_rideRoundsEV L D hE P Lh _ _ _ _) fun rr _ ↦
        (QK.fq_vacRounds L _ 2 4 (by norm_num) _ 3).bind_ret fun _ _ ↦ trivial
    · simp only [ite_eq_right hL]
      exact QK.FollowsQ.bind (fq_rideRoundsEV L D hE P Lh _ _ _ _) fun rr _ ↦ hc rr
  | H =>
    rw [layerRK_H hk, show hostItemsRKEV kd P κ Lh = hostItemsRHEV kd P κ Lh by simp only [hostItemsRKEV, hk]]
    unfold hostItemsRHEV
    simp only [opsOf_append]
    unfold layerRH
    refine QK.FollowsQ.bind (QK.fq_e2Reads L 47) fun _ _ ↦ QK.FollowsQ.bind (o₁ := []) (QK.fq_require _) fun _ _ ↦
      QK.FollowsQ.bind (QK.fq_e2Sample L _ 6) fun s _ ↦ ?_
    refine QK.FollowsQ.bind ((QK.fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
    exact QK.FollowsQ.bind (fq_rideRoundsNEV L D hE kd P Lh _ _ _ _) fun rr _ ↦
      fq_mono (fun r hr ↦ by rw [hr, hvp, hpt]) (fq_pivotR L P Lh _ _ cl s vp.2 _)

private theorem fq_layersRKEV {σ : Type} (D : Driver σ)
    (hE : ∀ r pt d, QK.FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItemsEV r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (cl : KClaim E2) (st : St σ), cl.point.length = κ - 4 →
    QK.FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layersRK kd D P κ Ls cl st)
      (opsOf L (Ls.flatMap (hostItemsRKEV kd P κ)))
  | [], _, _, hpt => ⟨rfl, hpt⟩
  | Lh :: Ls, cl, st, hpt => by
    rw [List.flatMap_cons, opsOf_append]
    exact QK.FollowsQ.bind (fq_layerRKEV L D hE kd P κ Lh cl st hpt) fun r hr ↦
      fq_layersRKEV D hE kd P κ Ls r.1 r.2 hr

private theorem fq_treeEndFrob6 (κ : ℕ) (cl : KClaim E2) :
    QK.FollowsQ (fun _ ↦ True) (treeEndFrob6 κ cl) (opsOf L (rep 8 (rnd 2 2))) := by
  unfold treeEndFrob6
  exact (QK.fq_sumcheck L _ 2 3 (by norm_num) 8 _).bind_ret fun _ _ ↦ trivial

/-- **`treeProgRKFrob` follows `treeItemsRKEV`**. -/
theorem treeProgRKFrob_follows (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    Lvm6.Follows (treeProgRKFrob Ride.kdH (drvEV Ti pw acc) Ride.PH 18)
      (opsOf L (treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf preE))) := by
  refine QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
  unfold treeItemsRKEV
  simp only [opsOf_append]
  unfold treeProgRKFrob
  refine QK.FollowsQ.bind (QK.fq_kReads L 4) fun _ _ ↦ QK.FollowsQ.bind (QK.fq_gPoint L _ 5 16) fun ρ hρ ↦
    QK.FollowsQ.bind (QK.fq_e2Reads L 8) fun _ _ ↦ QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun u _ ↦
    QK.FollowsQ.bind (QK.fq_e2Reads L 21) fun _ _ ↦ QK.FollowsQ.bind (QK.fq_gPoint L _ 3 4) fun lanes _ ↦
    QK.FollowsQ.bind (fq_drvPre L) fun d _ ↦ ?_
  refine QK.FollowsQ.bind (fq_layersRKEV L (drvEV Ti pw acc) (fq_drvEndEV L Ti pw acc)
      Ride.kdH Ride.PH 18 (List.range 24) _ _ ?_) fun r _ ↦
    (fq_treeEndFrob6 L 18 r.1).bind_ret fun _ _ ↦ trivial
  show ((u :: ρ).drop 4).length = 14
  rw [List.length_drop, List.length_cons, hρ]

/-- **`rideProgSEV` follows `rideItemsEV` at any level table `L`**. -/
theorem rideProgSEV_follows (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Follows (rideProgSEV inst sh x) (opsOf L rideItemsEV) := by
  unfold rideProgSEV
  split_ifs with hs
  · have hlog : sh.logN + 1 = 18 := by have h1 := hs.1.1; have h2 : sh.M = 22 := hs.2.2; omega
    rw [hlog]
    unfold rideProgEV rideItemsEV
    rw [Lvm6.opsOf_append]
    refine Lvm6.Follows.bind' (treeProgRKFrob_follows L (inst x).Ti (inst x).pw (inst x).acc) fun r ↦ ?_
    rw [← List.append_nil (opsOf L frobEndItems)]
    exact Lvm6.Follows.bind' (frobEnd6_follows L _ _) fun _ ↦ rfl
  · trivial

end FollowEV

private theorem nocap_rideItemsEV : ∀ ht w, Op.cap ht w ∉ opsOf [] rideItemsEV :=
  QK.ops_nocap [] _ (by unfold QK.AllS; decide +kernel)

/-- **`rideProgSEV` commits nothing**. -/
theorem rideProgSEV_noCommit (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Stmt.noCommit (rideProgSEV inst sh x) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((rideProgSEV_follows [] inst sh x).noCommit nocap_rideItemsEV) hr

open Lvm6.Mb in
/-- **`rideProgSEV` returns multiaffine claims** (both `fcl` and all 47 stacked claims). -/
theorem rideProgSEV_ma (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    RetAll (fun o : Lvm6.StackClaim6 × List Lvm6.StackClaim6 ↦
      o.1.Multiaffine sh.M ∧ ∀ c ∈ o.2, c.Multiaffine sh.M) (rideProgSEV inst sh x) := by
  unfold rideProgSEV
  split_ifs
  · unfold rideProgEV
    refine RetAll.bind (RetAll.of_forall (fun r ↦ ?_) _)
    refine RetAll.bind (RetAll.mono (fun fo hfo ↦ ?_) (frobEnd6_ma sh.M (treeBitClaim r.1) (spBitClaim r.2)))
    refine ⟨hfo, fun c hc ↦ ?_⟩
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact Lvm6.eqClaims_multiaffine sh.M (K.treeColsS (sh.logN + 1) x.h r.1.toDummy) c hc
    · simp only [spClaimsEV, SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact Lvm6.eqClaim_multiaffine _ _ _
      · exact Lvm6.eqClaim_multiaffine _ _ _
      all_goals
        refine IsMA.multiaffine ?_
        dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · have hout := typedClaimsE_ma (inst x).Ti r.2.ry r.2.rv
      simp only [Ty.claimsOnStack, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | hc
      · exact (Lvm6.isMA_above ⟨16, Ty.recOff⟩ (hout.1 c' hc') sh.M).multiaffine
      · exact (hout.2 c hc sh.M).multiaffine
  · trivial

end Lvm6.K.RideP.EV

/-! ## Part 3. `PhasesF`, `prog6F`, Certificate Chain, and Deployed `phasesFEV` -/

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.Whir.PQ2Iface Lvm6.PQ2Params17
open scoped ENNReal NNReal

/-- **Stage-2 FROB6 + H-PQ2 phases**: `ride` produces `(fcl, stacked)` BEFORE `.B`,
`ring` (`batchOnly6S`) batches `fcl :: c0 :: stacked` AFTER `.B`. -/
structure PhasesF where
  commit : Shape → VerifierProgram StackClaim6
  ride : Shape → Hdr → VerifierProgram (StackClaim6 × List StackClaim6)
  ring : Shape → StackClaim6 → List StackClaim6 → VerifierProgram StackClaim6
  whir : Shape → StackClaim6 → VerifierProgram Bool

variable (Φ : PhasesF)

def batchJF (sh : Shape) (fcl : StackClaim6) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (st.length + 1 ≤ sh.J₀) >>= fun _ ↦ Φ.ring sh fcl st

def rest6F (sh : Shape) (x : Hdr) (c0 : StackClaim6) : VerifierProgram Bool :=
  Φ.ride sh x >>= fun o ↦ batchJF Φ sh o.1 (c0 :: o.2) >>= fun cl ↦ Φ.whir sh cl

def prog6F (sh : Shape) (_vk : Digest) (x : List UInt8) : VerifierProgram Bool :=
  Φ.commit sh >>= fun c0 ↦ rest6F Φ sh (hdrView sh x) c0

/-- **Batch-only ring spec** (`batchOnly6S_spec` shape). -/
def Stmt.ringSpecFrob (ring : Shape → StackClaim6 → List StackClaim6 → VerifierProgram StackClaim6) : Prop :=
  ∀ sh fcl st, st.length + 1 ≤ sh.J₀ → fcl.Multiaffine sh.M → (∀ c ∈ st, c.Multiaffine sh.M) →
    ∀ (C : List Ev → Set Stack) (G : List Ev → Prop),
      (∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) →
      (∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) →
      Nonempty (Spec (ring sh fcl st) G
        (fun cl h ↦ cl.Multiaffine sh.M ∧
          ∀ q ∈ C h, cl.Holds sh.M q → fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0)

theorem ringSpecFrob_batchOnly6S : Stmt.ringSpecFrob batchOnly6S :=
  fun sh fcl st hJ hmaF hmaS C G hC hcard ↦ ⟨batchOnly6S_spec sh fcl st hJ hmaF hmaS C G hC hcard⟩

structure PhaseSpecsF (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) : Prop where
  commit : Stmt.commitSpec6 I Φ.commit
  ride : rideSpecF Φ.ride SGood TGood
  ring : Stmt.ringSpecFrob Φ.ring
  opening : Stmt.openSpec6 I Φ.whir
  listL : ∀ sh, (I sh).L₀ ≤ sh.L₀
  ncRide : ∀ sh x, Stmt.noCommit (Φ.ride sh x)
  ncRing : ∀ sh fcl st, Stmt.noCommit (Φ.ring sh fcl st)
  maCommit : Stmt.commitMA Φ.commit
  maRide : ∀ sh x, RetAll (fun o : StackClaim6 × List StackClaim6 ↦
    o.1.Multiaffine sh.M ∧ ∀ c ∈ o.2, c.Multiaffine sh.M) (Φ.ride sh x)

section ChainF

variable {Φ} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecsF Φ I SGood TGood) (sh : Shape)

noncomputable def batchSpecF (fcl : StackClaim6) (st : List StackClaim6)
    (hmaF : fcl.Multiaffine sh.M) (hmaS : ∀ c ∈ st, c.Multiaffine sh.M) :
    Spec (batchJF Φ sh fcl st)
      (fun h ↦ ((I sh).pinned h ∧ (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun cl h ↦ (cl.Multiaffine sh.M ∧ Doomed (I sh).ball (fun q ↦ cl.Holds sh.M q) h) ∧
        ((I sh).pinned h ∧ (commits h).length = 1)) εI 0 0 :=
  (Spec.require (c := st.length + 1 ≤ sh.J₀) (Post := fun _ h ↦ (((I sh).pinned h ∧
      (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h) ∧
      st.length + 1 ≤ sh.J₀) fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦
    if hc : st.length + 1 ≤ sh.J₀ then
      let Cbad : List Ev → Set Stack :=
        fun h ↦ {q | q ∈ (I sh).ball h ∧ ¬ (fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}
      ((H.ring sh fcl st hc hmaF hmaS (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).some.frame
        (fun h ↦ ((I sh).pinned h ∧ (commits h).length = 1) ∧ Doomed (I sh).ball
          (fun q ↦ fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h)
        (fun h₀ l hr hj ↦
          ⟨⟨(I sh).pinned_append h₀ l hj.1.1, by
            rw [VerifierProgram.commits_app, H.ncRing sh fcl st h₀ l hr, List.append_nil]; exact hj.1.2⟩,
            fun q hq hgood ↦ hj.2 q ((I sh).ball_append h₀ l hj.1.1 ▸ hq) hgood⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩)
        (fun cl h ⟨⟨hcl, himp⟩, ⟨hpin, hbad⟩⟩ ↦ ⟨⟨hcl, fun q hq hclh ↦ hbad q hq (himp q hq hclh)⟩, hpin⟩)
        le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
noncomputable def doomChainF (x : Hdr) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6F Φ sh x c0)
      (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh x q) h)
      (fun b _ ↦ b = false) εI 0 0 :=
  (((phaseSpec sh (H.ride sh x) (H.ncRide sh x) c0 (fun _ ↦ True)).retInv _ (H.maRide sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.mono fun q hq ↦ hq.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hma : o.1.Multiaffine sh.M ∧ ∀ c ∈ o.2, c.Multiaffine sh.M then
  ((batchSpecF H sh o.1 (c0 :: o.2) hma.1 (fun c hc ↦ by
      rcases List.mem_cons.1 hc with rfl | hc'; exacts [h0, hma.2 c hc'])).mono
    (fun _ hp ↦ ⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
      fun q ⟨hf, hst⟩ ↦ ⟨hst c0 List.mem_cons_self, ⟨hf, fun c hc ↦ hst c (List.mem_cons_of_mem _ hc)⟩, trivial⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  if hcl : cl.Multiaffine sh.M then
    (H.opening sh cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hma hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

variable {GWc : Shape → StackClaim6 → List Ev → Prop} (HG : Stmt.openGoodC GWc Φ.whir)

open Classical in
noncomputable def extChainGF (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6F Φ sh (hdrView sh x) c0) (ExtT I SGood TGood sh x c0)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((extTSpec sh (Φ.ride sh (hdrView sh x)) (H.ncRide sh _) x c0).retInv
    (fun o : StackClaim6 × List StackClaim6 ↦ o.1.Multiaffine sh.M ∧ ∀ c ∈ o.2, c.Multiaffine sh.M)
    (H.maRide sh _).ret).bind' fun o ↦
  if hma : o.1.Multiaffine sh.M ∧ ∀ c ∈ o.2, c.Multiaffine sh.M then
  ((Spec.require (c := (c0 :: o.2).length + 1 ≤ sh.J₀)
      (Post := fun _ h ↦ ExtT I SGood TGood sh x c0 h ∧ (c0 :: o.2).length + 1 ≤ sh.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: o.2).length + 1 ≤ sh.J₀ then
      ((H.ring sh o.1 (c0 :: o.2) hc hma.1 (fun c hc' ↦ by
          rcases List.mem_cons.1 hc' with rfl | h'; exacts [h0, hma.2 c h'])
          (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).some.frame
        (ExtT I SGood TGood sh x c0) fun h₀ l hr hj ↦
          extT_append sh x c0 (H.ncRing sh _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  ((HG sh cl).some.frame
    (fun h ↦ ExtAll I SGood TGood sh x h ∧ cl.Multiaffine sh.M ∧ BatchTie I sh cl h)
    fun h₀ l _ h ↦ ⟨extAll_append sh x h₀ l h.1, h.2.1, batchTie_append l h.1.1 h.2.2⟩).mono
    (fun _ hp ↦ ⟨hp.2.1.2, hp.2.1.1, hp.1.1, fun q hq hcl ↦
      (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 List.mem_cons_self)⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hma hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def restSpecGF (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6F Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtT I SGood TGood sh x c0)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChainF H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainGF H sh HG x c0 h0
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, ⟨he, hp.2.1⟩, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
noncomputable def spec6GF (vk : Digest) (x : List UInt8) :
    Spec (prog6F Φ sh vk x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpecGF H sh HG x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainF

/-! ## Schedule, certificate, and V1 front for `PhasesF` -/

structure PhasesFollowF (Φ : PhasesF) (sh : Shape) (levs : List V.Lev)
    (rideItems openItems : List Item) : Prop where
  commit : Follows (Φ.commit sh) (opsOf levs sh.commitPart)
  ride : ∀ x, Follows (Φ.ride sh x) (opsOf levs rideItems)
  ring : ∀ fcl st, Follows (Φ.ring sh fcl st) (opsOf levs [.B, .G sh.gRing])
  whir : ∀ cl, Follows (Φ.whir sh cl) (opsOf levs openItems)

theorem prog6F_sched {Φ : PhasesF} {sh : Shape} {levs : List V.Lev} {rideItems openItems : List Item}
    (h : PhasesFollowF Φ sh levs rideItems openItems) (vk : Digest) (x : List UInt8) :
    Follows (prog6F Φ sh vk x) (opsOf levs (sh.commitPart ++ rideItems ++ [.B, .G sh.gRing] ++ openItems)) := by
  simp only [opsOf_append, List.append_assoc]
  exact Follows.bind' h.commit fun _ ↦ Follows.bind' (h.ride _) fun _ ↦
    Follows.bind' (Follows.bind' (o₁ := []) (o₂ := opsOf levs [.B, .G sh.gRing])
      (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl

theorem prog6F_noGrind {Φ : PhasesF} {sh : Shape} {levs : List V.Lev} {rideItems openItems : List Item}
    (h : PhasesFollowF Φ sh levs rideItems openItems) (vk : Digest) (x : List UInt8) :
    (prog6F Φ sh vk x).NoGrind :=
  (prog6F_sched h vk x).noGrind

noncomputable def SI6GFT (tv : Shape → V.VShape) {Φ : PhasesF} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} (H : PhaseSpecsF Φ I SGood TGood)
    {GWc : Shape → StackClaim6 → List Ev → Prop} (HG : Stmt.openGoodC GWc Φ.whir)
    (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOfT tv (prog6F Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6GF H sh HG vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

noncomputable def kcertAsmGFT (tv : Shape → V.VShape) {Φ : PhasesF} {sh : Shape} {levs : List V.Lev}
    {rideItems openItems : List Item} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {R : Digest → Wit → Prop} {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsF Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir)
    (hF : PhasesFollowF Φ sh levs rideItems openItems) (vk : Digest)
    (X : Ext6 (schemeOfT tv (prog6F Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)) :
    KCert (schemeOfT tv (prog6F Φ) sh vk) R :=
  kcert6T tv (prog6F Φ) sh vk (SI6GFT tv H HG sh vk) zero_le_εI6 (prog6F_noGrind hF vk) X

theorem sound_asmGFT (tv : Shape → V.VShape) {VS : Shape → SProg}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : PhasesF} {sh : Shape} {levs : List V.Lev} {rideItems openItems : List Item}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsF Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir)
    (hF : PhasesFollowF Φ sh levs rideItems openItems)
    (X : ∀ vk, Ext6 (schemeOfT tv (prog6F Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmGFT tv H HG hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOfT tv (prog6F Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6T (Ext := fun _ x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)
    (fun vk ↦ SI6GFT tv H HG sh vk) zero_le_εI6 (fun vk ↦ prog6F_noGrind hF vk) X hE

theorem goodL6FT (tv : Shape → V.VShape) {Φ : PhasesF} {sh : Shape} {levs : List V.Lev}
    {rideItems openItems : List Item} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsF Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir)
    (hF : PhasesFollowF Φ sh levs rideItems openItems) (vk : Digest) {R : Digest → Wit → Prop}
    (X : Ext6 (schemeOfT tv (prog6F Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (c : Digest) (π : RecursionFast.Proof) (L : Log)
    (hA : Avail (kcertAsmGFT tv H HG hF vk X) c π L) (x : List UInt8) (h : List Ev)
    (hE : (schemeOfT tv (prog6F Φ) sh vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) :
    ExtAll I SGood TGood sh x h ∧ RG I GWc sh h :=
  ext_of_availT hA hE

def F6FT (tv : Shape → V.VShape) (Φ : PhasesF) (sh : Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) :
    Bool :=
  V.replay (prog6F Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (tv sh)))) (acc.map (V.NV.val π)).reverse

def VSasmFT (tv : Shape → V.VShape) (Φ : PhasesF) (sh : Shape) : SProg :=
  fun vk c π ↦ V.VS6 (tv sh) (F6FT tv Φ sh vk) vk c π

theorem refines6_asmFT (tv : Shape → V.VShape) (Φ : PhasesF) (sh : Shape) :
    Refines (VSasmFT tv Φ sh) (schemeV (schemeOfT tv (prog6F Φ) sh)) := by
  intro vk L c π _ h
  rw [VSasmFT, V.VS6_refines (tv sh) vk (fun x acc ↦ V.replay (prog6F Φ sh vk x) acc.reverse)
    (F6FT tv Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (tv sh) vk (prog6F Φ sh vk) L c π h

/-! ## Deployed EV10 phases (`phasesFEV`), schedule lock, and message format `fmtFEV` -/

/-- **Deployed EV10 (`FROB6 + H-PQ2 R=8`) phases**. -/
noncomputable def phasesFEV (inst : Hdr → Ty.TyInst6) : PhasesF where
  commit := (V.phasesW inst).commit
  ride := rideProgSEV inst
  ring := batchOnly6S
  whir := whirAt Whir.PQ.TermP1.whirPPQ2

theorem phaseSpecsFEV (inst : Hdr → Ty.TyInst6) :
    PhaseSpecsF (phasesFEV inst) Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) :=
  have H := V.phaseSpecsW inst
  ⟨H.commit, rideSpecSEV inst, ringSpecFrob_batchOnly6S, openSpec6_PQ2, H.listL,
    rideProgSEV_noCommit inst, batchOnly6S_nc, H.maCommit, rideProgSEV_ma inst⟩

theorem openGoodFEV (inst : Hdr → Ty.TyInst6) :
    Stmt.openGoodC GWDcPQ2 (phasesFEV inst).whir :=
  openGood_PQ2C

theorem commit6_follows_levsPQ2 :
    Follows (commit6 P17) (opsOf levsPQ2 P17.commitPart) := by
  have h : opsOf levsPQ2 P17.commitPart = opsOf P17.levs P17.commitPart := by decide
  rw [h]
  exact commit6_follows P17

theorem batchOnly6S_follows_levsPQ2 (fcl : StackClaim6) (st : List StackClaim6) :
    Follows (batchOnly6S P17 fcl st) (opsOf levsPQ2 [.B, .G P17.gRing]) := by
  have h : opsOf levsPQ2 [.B, .G P17.gRing] = opsOf P17.levs [.B, .G P17.gRing] := by decide
  rw [h]
  exact batchOnly6S_follows P17 fcl st

theorem phasesFollowFEV (inst : Hdr → Ty.TyInst6) :
    PhasesFollowF (phasesFEV inst) P17 levsPQ2 rideItemsEV (Ride.itemsOf s66PQ2) :=
  ⟨commit6_follows_levsPQ2, rideProgSEV_follows levsPQ2 inst P17, batchOnly6S_follows_levsPQ2,
    fun cl ↦ by
      show Follows (whirAt Whir.PQ.TermP1.whirPPQ2 P17 cl) _
      unfold whirAt; rw [ite_eq_left (by decide : openKey P17 = true)]
      exact whirPPQ2_follows cl⟩

/-- **Exact schedule lock (`decide +kernel`)**: the 4 EV10 phase item lists concatenate to `itsPQ2`! -/
theorem sched2EV_items :
    P17.commitPart ++ rideItemsEV ++ [.B, .G P17.gRing] ++ Ride.itemsOf s66PQ2 = itsPQ2 := by
  decide +kernel

/-- **`prog6F (phasesFEV inst) P17` follows `itsPQ2` on `levsPQ2`**. -/
theorem prog6FEV_sched2 (inst : Hdr → Ty.TyInst6) (vk : Digest) (x : List UInt8) :
    Follows (prog6F (phasesFEV inst) P17 vk x) (opsOf levsPQ2 itsPQ2) := by
  have h := prog6F_sched (phasesFollowFEV inst) vk x
  rwa [sched2EV_items] at h

/-- **Message format check (`decide +kernel`)** for `itsPQ2` on `levsPQ2` (`offsR`, `N = 32`, no 32-byte segment). -/
theorem fmt_stage2PQ2 :
    fmtOk id 8 (V.capOfL levsPQ2) offsR false (opsOf levsPQ2 itsPQ2) (V.widths itsPQ2) = true := by
  decide +kernel

/-- **Format of the deployed EV10 scheme** under any certificate (`Scheme.Fmt`). -/
noncomputable def fmtFEV (inst : Hdr → Ty.TyInst6) (vk : Digest) {R : Digest → Wit → Prop}
    (C : KCert (schemeOfT (fun _ ↦ Multiproof.SmallCaps2.vS2) (prog6F (phasesFEV inst)) P17 vk) R) :
    Scheme.Fmt C :=
  fmtOfOps C offsR 32 offsR_le (by norm_num) (fun _ => id) 8
    (fun _ => opsOf levsPQ2 itsPQ2) (fun _ => V.widths itsPQ2)
    (fun _ => false) (fun x => prog6FEV_sched2 inst vk x) (fun _ _ => rfl) (fun _ => fmt_stage2PQ2)
    fun _ h => by cases h

end Lvm6
