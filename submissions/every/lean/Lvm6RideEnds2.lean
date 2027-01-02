-- New for M-c3e (C7 stage 2, package 3, E-assembly item 1, the remaining end obligations): the end programs of `drv`
-- for the wiring (with A23), the sponge's input end, its middle chain and the link, as doom transfers in the form
-- `EndOKD` asks, stated without the driver invariant (threaded through `A`).
import Lvm6RideEnds

/-!
# The riders' remaining ends (E-assembly, item 1: the cases of `EndOKD`)

Each lemma is one branch of `drvEnd`, from doom of `c = W + μ·Fr r d pt ∧ A` to doom of `c + μ·endF = W ∧ (the end's
output relation) ∧ A`; the new state is `d` with the end's fields set. Each is the tail of today's spec after its
sumcheck, with the host's check in place of the `require`.

* **`wireEnd_spec`**: `vs`, `rv`, A23 (`accSpecQE`; no `AccOkE` needed: a bad accumulator makes A23 reject); output the four
  region values at `r_y = pt` (`RegsZ`, `RegsE` on the typed words). Needs the words' `z̃(r_y)` split (`hzE`, at the
  top `mleZ_zOfE`).
* **`spEndEnd_spec`**: the 64 slices; output `SlicesTrue6` at `point_{<12} ++ pt` (`final_spFB`).
* **`spOutEnd_spec`**: `c_out`; output `stepMleK (12 + 8) (r ++ pt) col = c_out` (`WmFB_eq`, `QmFB_full`).
* **`linkEnd_spec`**: the four values; output `KsClaimsE2` at `pt` (`FksF_end`).
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

variable {β : Type}

/-! ## The wiring -/

/-- The four region values at `r_y` on words `z` (`Ty.RegsE` at `z = zE Ti L pw q`). -/
def RegsZ (Ti : Ty.TInst6) (z : ℕ → Lvm.FK) (ry rv : List E2) : Prop :=
  rv.getD 0 0 = Ty.regSumT Ti (· == .com) (Ty.zwE z) ry ∧
    rv.getD 1 0 = Ty.regSumT Ti (· == .sflat) (Ty.zwE z) ry ∧
    rv.getD 2 0 = Ty.regSumT Ti (· == .sigma) (Ty.zwE z) ry ∧
    rv.getD 3 0 = Ty.regSumT Ti (· == .ks) (Ty.zwE z) ry

theorem regsE_iff (Ti : Ty.TInst6) (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK) (ry rv : List E2) :
    ∀ q, Ty.RegsE Ti L pw ry rv q ↔ RegsZ Ti (Ty.zE Ti L pw q) ry rv := fun _ ↦ Iff.rfl

/-- The `z̃(r_y)` split of the words the families read (at the top: `Ty.mleZ_zOfE`). -/
def MleZOk (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (W : WitR β) : Prop :=
  ∀ q (ry : List E2), ry.length = Lvm.Typed.yVars →
    Ty.mleYE ry (Ty.zwE (W.z q)) =
      Ty.regSumT Ti (· == .com) (Ty.zwE (W.z q)) ry + Ty.regSumT Ti (· == .sflat) (Ty.zwE (W.z q)) ry +
        Ty.regSumT Ti (· == .sigma) (Ty.zwE (W.z q)) ry + Ty.regSumT Ti (· == .ks) (Ty.zwE (W.z q)) ry +
          Ty.virtE Ti pw ry

/-- The wiring's end value on `vs`, `rv`. -/
noncomputable def endWire (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (d : RSt) (pt vs rv : List E2) : E2 :=
  Ty.wGE d.γ vs * (sumF rv + Ty.virtE Ti pw pt)

/-- **The wiring's end identity**: on true `vs` and `rv`, the end value is the family at `pt`. -/
theorem endF_wire (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (W : WitR β) (hz : MleZOk Ti pw W) (d : RSt) (pt : List E2)
    (hpt : pt.length = Lvm.Typed.yVars) (vs rv : List E2) (hrv : rv.length = 4) (q : β)
    (hV : ∀ o < 4, vs.getD o 0 = Ty.matMleE Ti.Q Ti.lay o (d.rx ++ pt)) (hR : RegsZ Ti (W.z q) pt rv) :
    endWire Ti pw d pt vs rv = FrWire Ti W d pt q := by
  obtain ⟨h0, h1, h2, h3⟩ := hR
  rw [endWire, FrWire, tCubeSumF_full _ _ hpt, Ty.wireGE, Ty.wireME_vs Ti.Q Ti.lay d.γ d.rx pt vs hV,
    hz q pt hpt, Ty.sumF_fourE rv hrv, h0, h1, h2, h3]

theorem errG_kappa : errG Ty.gKappa 1 ≤ εS := by
  have h := errG_le_εS (c := 1) (g := Ty.gKappa) (by unfold grpEps epsS; norm_num)
  simpa using h

theorem errG_t : errG Ty.gT Ty.phiVarsE ≤ εS := by
  have h := errG_le_εS (c := Ty.phiVarsE) (g := Ty.gT) (by unfold grpEps epsS; norm_num)
  simpa using h

variable {C : List Ev → Set β}

open Classical in
/-- **The wiring's end** in `EndOKD`'s form: `vs`, `rv`, then A23 at `r_x ++ pt` (when A23's `AccGoodE` fails, A23
rejects but with `errG gKappa 1`, `errG gT 43`; when it holds, `vs` are true; the incoming accumulator's `AccOkE` is
not needed in the precondition). Afterwards the region values are true at `r_y = pt`. -/
noncomputable def wireEnd_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (hacc : acc.1.length = Ty.phiVarsE) (W : WitR β) (hz : MleZOk Ti pw W) (d : RSt)
    (hrx : d.rx.length = Lvm.Typed.xVars) (pt : List E2) (hpt : pt.length = Lvm.Typed.yVars) (Wf : β → E2)
    (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .wire pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrWire Ti W d pt q ∧ A q))
      (fun res h ↦ (∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ RegsZ Ti (W.z q) res.2.ry res.2.rv ∧ A q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (d.rx ++ pt) vs >>= fun _ ↦
      pure (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv }))
    (by simp only [drvEnd, endWire, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun vs ↦ ?_
  by_cases hvs : vs.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  refine ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl).bind' fun rv ↦ ?_
  by_cases hrv : rv.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  have hr : (d.rx ++ pt).length = Lvm.Typed.xVars + Lvm.Typed.yVars := by
    rw [List.length_append, hrx, hpt]
  refine ((Ty.accSpecQE Ti.Q Ti.lay (yIn := acc.2) acc.1 (d.rx ++ pt) vs hacc hr hvs
      (Doomed C (fun q ↦ c + μ * endWire Ti pw d pt vs rv = Wf q ∧ RegsZ Ti (W.z q) pt rv ∧ A q))
      (fun _ _ hl hm ↦ (Doomed.append hst ((Ty.nc_accProgE _ _ _ _ _ _).reach_commits hl)).2 hm)
      errG_kappa errG_t).mono
    (fun _ hp ↦ by
      by_cases hg : Ty.AccGoodE acc.2 acc.1 Ti.Q Ti.lay vs (d.rx ++ pt)
      · refine .inr (Doomed.mono hp.2 fun q ⟨hc, hreg, hA⟩ ↦ ⟨?_, hA⟩)
        have hV : ∀ o < 4, vs.getD o 0 = Ty.matMleE Ti.Q Ti.lay o (d.rx ++ pt) := fun o ho ↦ by
          have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
          rw [Ty.deltaE, sub_eq_zero] at h0
          exact h0
        rw [endF_wire Ti pw W hz d pt hpt vs rv hrv q hV hreg] at hc
        rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · exact .inl hg)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦
      (∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ RegsZ Ti (W.z q) res.2.ry res.2.rv ∧ A q) h)
    (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv })).mono
    (fun _ hd ↦ ⟨⟨vs, rv, hrv, rfl⟩, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The sponge's input end -/

/-- The input end's value on the slices `s`. -/
noncomputable def endSpE (d : RSt) (pt s : List E2) : E2 :=
  ∑ z ∈ range 64, KB.spWtB (d.cl.point.drop hS) d.cl.weights pt z * s.getD z 0

/-- **The input end's identity**: on true slices, the end value is the family at `pt`. -/
theorem endF_spEnd (W : WitR β) (d : RSt) (hd : KB.ClaimShapeG hS 2 d.cl) (pt : List E2) (hpt : pt.length = 8)
    (s : List E2) (q : β) (hs : SlicesTrue6 (hS + 8) (W.qk q) (d.cl.point.take hS ++ pt) s) :
    endSpE d pt s = FrSpEnd W d pt q :=
  KB.final_spFB hS (W.qk q) d.cl hd hpt _ hs rfl

/-- **The sponge's input end** in `EndOKD`'s form: the 64 slices; afterwards they are true at
`point_{<12} ++ pt`. -/
noncomputable def spEndEnd_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (W : WitR β) (d : RSt) (hd : KB.ClaimShapeG hS 2 d.cl) (pt : List E2) (hpt : pt.length = 8) (Wf : β → E2)
    (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .spEnd pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrSpEnd W d pt q ∧ A q))
      (fun res h ↦ (∃ s, s.length = 64 ∧ res.2 = { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ SlicesTrue6 (hS + 8) (W.qk q) res.2.en.pt res.2.en.s ∧ A q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Reads 64 >>= fun s ↦
      pure (c + μ * endSpE d pt s, { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ }))
    (by simp only [drvEnd, endSpE, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 63).bind' fun s ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦
      (∃ s, s.length = 64 ∧ res.2 = { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ SlicesTrue6 (hS + 8) (W.qk q) res.2.en.pt res.2.en.s ∧ A q) h)
    (c + μ * endSpE d pt s, { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ })).mono
    (fun _ (hp : s.length = 63 + 1 ∧ _) ↦ ⟨⟨s, hp.1, rfl⟩, Doomed.mono hp.2 fun q ⟨hc, hs, hA⟩ ↦ ⟨by
      rw [endF_spEnd W d hd pt hpt s q hs] at hc
      rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The middle chain -/

/-- The middle chain's end value on `c_out`. -/
noncomputable def endSpO (d : RSt) (pt : List E2) (cout : E2) : E2 :=
  KB.midWtB (d.sl.take 2) (d.sl.drop 2) pt * cout

/-- **The middle chain's end identity**: on the true `c_out`, the end value is the family at `pt`. -/
theorem endF_spOut (W : WitR β) (d : RSt) (hr : d.r.length = hS) (pt : List E2) (hpt : pt.length = 8)
    (cout : E2) (q : β) (hc : stepMleK (hS + 8) (d.r ++ pt) (W.col q) = cout) :
    endSpO d pt cout = FrSpOut W d pt q := by
  rw [endSpO, FrSpOut, KB.FmFB, cubeSumF_full _ hpt, KB.WmFB_eq, KB.QmFB_full _ hr hpt, hc]

/-- **The middle chain's end** in `EndOKD`'s form: `c_out`; afterwards it is the column's value at `r ++ pt`. -/
noncomputable def spOutEnd_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (W : WitR β) (d : RSt) (hr : d.r.length = hS) (pt : List E2) (hpt : pt.length = 8) (Wf : β → E2)
    (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .spOut pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrSpOut W d pt q ∧ A q))
      (fun res h ↦ (∃ cout, res.2 = { d with ϱm := pt, cout := cout }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ stepMleK (hS + 8) (d.r ++ res.2.ϱm) (W.col q) = res.2.cout ∧ A q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Read >>= fun cout ↦
      pure (c + μ * endSpO d pt cout, { d with ϱm := pt, cout := cout }))
    (by simp only [drvEnd, endSpO, bind_assoc, pure_bind]) ?_
  refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun cout ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦ (∃ cout, res.2 = { d with ϱm := pt, cout := cout }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ stepMleK (hS + 8) (d.r ++ res.2.ϱm) (W.col q) = res.2.cout ∧ A q) h)
    (c + μ * endSpO d pt cout, { d with ϱm := pt, cout := cout })).mono
    (fun _ hp ↦ ⟨⟨cout, rfl⟩, Doomed.mono hp fun q ⟨hc, hcol, hA⟩ ↦ ⟨by
      rw [endF_spOut W d hr pt hpt cout q hcol] at hc
      rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The link -/

/-- The link's end value on its four values. -/
noncomputable def endLk (d : RSt) (pt vals : List E2) : E2 :=
  contShiftF SP.contRows6 (d.kchal.take hS) pt * vals.getD 0 0 +
    eqEvalF (d.kchal.take hS) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)

/-- **The link's end identity**: on true values, the end value is the family at `pt`. -/
theorem endF_link (W : WitR β) (d : RSt) (hk : d.kchal.length = hS + 5) (pt : List E2) (hpt : pt.length = hS)
    (vals : List E2) (q : β)
    (hv : KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) pt vals) :
    endLk d pt vals = FrLink W d pt q := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hr : (d.kchal.take hS).length = hS := by rw [List.length_take, hk]; omega
  rw [endLk, FrLink, FksF_end hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q) _ (by norm_num)
    SP.contRows6_nodup SP.contRows6_bounds hr hpt, h1, h2, h3, h4]

/-- **The link's end** in `EndOKD`'s form: the four values; afterwards `KsClaimsE2` holds at `pt`. -/
noncomputable def linkEnd_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (W : WitR β) (d : RSt) (hk : d.kchal.length = hS + 5) (pt : List E2) (hpt : pt.length = hS) (Wf : β → E2)
    (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .link pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrLink W d pt q ∧ A q))
      (fun res h ↦ (∃ vals, res.2 = { d with lpt := pt, lfin := endLk d pt vals, vals := vals }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧
          KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) res.2.lpt res.2.vals ∧ A q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Reads 4 >>= fun vals ↦
      pure (c + μ * endLk d pt vals, { d with lpt := pt, lfin := endLk d pt vals, vals := vals }))
    (by simp only [drvEnd, endLk, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun vals ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦
      (∃ vals, res.2 = { d with lpt := pt, lfin := endLk d pt vals, vals := vals }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧
          KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) res.2.lpt res.2.vals ∧ A q) h)
    (c + μ * endLk d pt vals, { d with lpt := pt, lfin := endLk d pt vals, vals := vals })).mono
    (fun _ (hp : vals.length = 3 + 1 ∧ _) ↦ ⟨⟨vals, rfl⟩, Doomed.mono hp.2 fun q ⟨hc, hv, hA⟩ ↦ ⟨by
      rw [endF_link W d hk pt hpt vals q hv] at hc
      rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

#print axioms wireEnd_spec
#print axioms spEndEnd_spec
#print axioms spOutEnd_spec
#print axioms linkEnd_spec

end Lvm6.K.RideP
