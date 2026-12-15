import CombinedCommit
import Subfield32Ladder

/- Adapted from Packed 56, CombinedCommit and Subfield32Ladder. Same OOD separation
   and level invariants with 23 leading zero bits in the proof-of-work lane.
   Ordinary single-word IOP only. -/
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000
namespace Lvm6.Subfield32.Deployed.Gated
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal


open Lvm6.Whir
open Classical in
theorem shrink (P : (Fin (43+1) → E2) → Prop) : grpE E2 23 43 P ≤ grpE E2 0 43 P := by
  unfold grpE
  rw [pow_zero,one_mul]
  have h : (2 : ℝ≥0∞)⁻¹ ^ 23 ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  exact ENNReal.div_le_div_right (mul_le_of_le_one_left (by positivity) h) _
open Classical in
theorem gateGroup (cs : List (ℕ × ℕ × Word)) :
    grpE E2 23 43 (fun u ↦ ¬ (cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)) ≤ eOodB2 ∨ cs.length ≠ 1 := by
  exact (grpE_good_leB2 cs).imp_left (fun h => (shrink _).trans h)

noncomputable def gateSpec0 : Spec (grp6 23 43) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB (gv (k := 44) z))) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB (gv (k := 44) z))) pt) (commits h)) ∧ z.length = 44) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 23 43 (by show 23 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
        (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) eOodB2
      (eOodB2_le.trans_lt Lvm6.εI_lt_one)
      (fun cs hl ↦ (gateGroup cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOodB2_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 44)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def gateSpec : Spec (grp6 23 43) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      (commits h)) Lvm6.εI 0 0 :=
  gateSpec0.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_lftB hz, ofFn_rgtB hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl


def guardedCommit : VerifierProgram (StackClaim6 × StackClaim6) := (VerifierProgram.readCommitment 26 64 >>= fun _ ↦ e2Sep >>= fun _ ↦
    grp6 23 43 >>= fun z ↦ e2Read >>= fun y ↦ e2Read >>= fun y' ↦
      (pure ((fun pt ↦ eqPt (z.take 22) pt, y), (fun pt ↦ eqPt (z.drop 22) pt, y')) :
        VerifierProgram (StackClaim6 × StackClaim6)))

theorem guarded_eq : guardedCommit = (VerifierProgram.readCommitment 26 64 >>= fun _ ↦ e2Sep >>= fun _ ↦
    grp6 23 43 >>= fun z ↦ e2Read >>= fun y ↦ e2Read >>= fun y' ↦
      (pure ((fun pt ↦ eqPt (z.take 22) pt, y), (fun pt ↦ eqPt (z.drop 22) pt, y')) :
        VerifierProgram (StackClaim6 × StackClaim6))) := rfl

noncomputable def guardedCore :
    Spec guardedCommit (fun h ↦ commits h = []) CorePostB Lvm6.εI 0 0 := by
  rw [guarded_eq]
  exact (cCommitB 26 64).bind' fun _ ↦ cSep.bind' fun _ ↦ gateSpec.bind' fun z ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      cs).bind' fun y ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      cs).bind' fun y' ↦
    (Spec.ret (Post := CorePostB) ((fun pt ↦ eqPt (z.take 22) pt, y), (fun pt ↦ eqPt (z.drop 22) pt, y'))).mono
      (fun _ hp ↦ ⟨hp.1, z.take 22, z.drop 22, y, y', rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem guarded_run {l : List Ev} {c : StackClaim6 × StackClaim6} (h : guardedCommit.after l = some (.ret c)) :
    ∃ (W : Word) (b x : E) (ds : List E) (y y' : E),
      l = [Ev.commit 26 64 W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) ∧
      ds.length = 44 ∧
      c = ((fun pt ↦ eqPt ((ds.map e2OfE).take 22) pt, e2OfE y),
        (fun pt ↦ eqPt ((ds.map e2OfE).drop 22) pt, e2OfE y')) := by
  rw [guarded_eq] at h
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨b, rfl⟩ := e2Sep_run h2
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y0, rfl, rfl⟩ := e2Read_run h4
  obtain ⟨y', l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨y1, rfl, rfl⟩ := e2Read_run h5
  obtain ⟨rfl, hc⟩ := after_ret_eq hE
  refine ⟨W, b, x, c :: cs, y0, y1, by simp, by simp [hlen], ?_⟩
  simpa using hc


noncomputable def guardedSpec :
    Spec guardedCommit (fun h ↦ commits h = [])
      (fun c h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (guardedCore.traceAnd (fun c h ↦ c.1 = claim0B h ∧ c.2 = claim1B h ∧ HasOodB h)
    (fun h₀ l c hp _ ha ↦ by
      obtain ⟨W, b, x, ds, y, y', rfl, hds, rfl⟩ := guarded_run ha
      obtain ⟨h1, h2, h3⟩ := claimB_run hp W b x y y' ds hds
      exact ⟨h1.symm, h2.symm, h3⟩)).mono (fun _ h ↦ h)
    (fun c h hp ↦ by
      obtain ⟨⟨hl, z0, z1, y0, y1, hc, hg⟩, hc0, hc1, hood⟩ := hp
      have e0 : (claim0B h).1 = fun pt ↦ eqPt z0 pt := by rw [← hc0, hc]
      have e1 : (claim1B h).1 = fun pt ↦ eqPt z1 pt := by rw [← hc1, hc]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballDB_ballCB h
        have a0 : evalSB (claim0B h).1 q = (claim0B h).2 := hq.2.1
        have a0' : evalSB (claim0B h).1 q' = (claim0B h).2 := hq'.2.1
        have a1 : evalSB (claim1B h).1 q = (claim1B h).2 := hq.2.2
        have a1' : evalSB (claim1B h).1 q' = (claim1B h).2 := hq'.2.2
        rw [e0] at a0 a0'
        rw [e1] at a1 a1'
        rcases hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne with h0 | h1
        · exact h0 (a0.trans a0'.symm)
        · exact h1 (a1.trans a1'.symm)
      · rw [hc0, hc1]
        exact ⟨fun hh ↦ ⟨hqb, hh.1, hh.2⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl


#print axioms guardedSpec
end Lvm6.Subfield32.Deployed.Gated
namespace Lvm6.Subfield32.Deployed.Gated
open Lvm6 Lvm6.Whir Lvm6.Params17BS

theorem allThreeRows : ∀ i ∈ List.range 3,
    listOKS stackedClaims (i == 0) (lvAt i) (2 ^ 41) = true := by decide +kernel

noncomputable def gate1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) 4 (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 1126515970263862 (2 ^ 41) 669649301456 12793 32 Lvm6.Params17BS.levels
    1 11 4 25 8 4 24 3 16 5 (69492 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


noncomputable def gate0 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 (2 ^ 25) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 1128721711120425 (2 ^ 41) 1481886239520 12768 32 Lvm6.Params17BS.levels
    0 15 6 26 12 4 25 5 21 4 (376496 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


noncomputable def guarded : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 :=
  .mid gate0 (.mid gate1 (.fin finB))

theorem guarded_ok : Lvm6.Whir.LadOKS Lvm6.Whir.εW guarded (2111260 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 0 15 6 26 12 4 25 5 21 4 (376496 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 1 11 4 25 8 4 24 3 16 5 (69492 - 4) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 8 4 24 2 13 5 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


#print axioms guarded_ok
end Lvm6.Subfield32.Deployed.Gated
