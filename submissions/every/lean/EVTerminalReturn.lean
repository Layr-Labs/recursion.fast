-- EV10 CC HAR & Opening Soundness Bridge:
-- Connects `ccGo` (`ccPre` + `ccGIEV`) + `EVSample` + `EVOpenSlots` + `Lvm6QCFrob6` + `Lvm6QCL1PQ2`
-- + `Lvm6QCPQ2` + `Lvm6PQ2Bridge` to `QC.RunsO M layOEV (whirPPQ2 (evBatch M (laneAt geo2 i2R) c0 r)) (· = true)`.
import Lvm6PQ2Bridge

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar
open RecursionFast LeanVM.Protocol.Compile
open Lvm Lvm.E2V LeanVM.Parameters Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge

/-! ## Part 1. Pure `VerifierProgram.after` bridge from `pq2FinP` to `finPQP (V2 bFmt)` -/

private theorem bind_ret_eq {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : p.bind f = .ret b) : ∃ a, p = .ret a ∧ f a = .ret b := by
  cases p <;> simp_all [VerifierProgram.bind]

private theorem after_bind_ret' {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {l : List Ev} {b : β} (h : (p.bind f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) := by
  rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, hr⟩ | ⟨a, l₁, l₂, hl, h1, _, h2⟩
  · obtain ⟨a, rfl, hfa⟩ := bind_ret_eq hr.symm
    exact ⟨a, l, [], by simp, hq, by simp [VerifierProgram.after, hfa]⟩
  · exact ⟨a, l₁, l₂, hl, h1, h2⟩

private theorem after_bind_app {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {l₁ : List Ev} {a : α} (h : p.after l₁ = some (.ret a)) (l₂ : List Ev) :
    (p >>= f).after (l₁ ++ l₂) = (f a).after l₂ :=
  VerifierProgram.after_bind_append f h l₂

private theorem after_ret_iff {α : Type} {a b : α} {l : List Ev} :
    (VerifierProgram.ret a).after l = some (.ret b) ↔ l = [] ∧ a = b := by
  cases l with
  | nil => simp [VerifierProgram.after]
  | cons _ _ => simp [VerifierProgram.after]

private theorem after_require_nil {c : Prop} [Decidable c] (hc : c) :
    (VerifierProgram.require c).after [] = some (.ret ()) := by
  simp [VerifierProgram.require, hc, VerifierProgram.after]

private theorem after_readFs_len : ∀ (n : ℕ) {l : List Ev} {xs : List E2},
    (Whir.readFs Whir.chalE2 n).after l = some (.ret xs) → xs.length = n
  | 0, l, xs, h => by
      obtain ⟨-, rfl⟩ := after_ret_iff.mp h
      rfl
  | n + 1, l, xs, h => by
      obtain ⟨x, l₁, l₂, _, _, h2⟩ := after_bind_ret' h
      obtain ⟨rest, l₃, l₄, _, h3, h4⟩ := after_bind_ret' h2
      obtain ⟨-, rfl⟩ := after_ret_iff.mp h4
      simp [after_readFs_len n h3]

private theorem after_kReads_len : ∀ (n : ℕ) {l : List Ev} {xs : List K},
    (Lvm6.K.kReads n).after l = some (.ret xs) → xs.length = n
  | 0, l, xs, h => by
      obtain ⟨-, rfl⟩ := after_ret_iff.mp h
      rfl
  | n + 1, l, xs, h => by
      obtain ⟨x, l₁, l₂, _, _, h2⟩ := after_bind_ret' h
      obtain ⟨rest, l₃, l₄, _, h3, h4⟩ := after_bind_ret' h2
      obtain ⟨-, rfl⟩ := after_ret_iff.mp h4
      simp [after_kReads_len n h3]

private theorem roundPoly_eq_roundD (cl c0 c2 r : E2) :
    Whir.roundPoly cl c0 c2 r = c0 + r * (cl + c2) + r ^ 2 * c2 := by
  unfold Whir.roundPoly
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.two_eq_zero, zero_mul, add_zero]
  ring

private theorem after_scLoopP_to_roundsD : ∀ (R : ℕ) (τ : List E2) (cl : E2) {l : List Ev}
    {rs : List E2} {cl' : E2},
    (scLoopP 2 R τ cl).after l = some (.ret (rs, cl')) →
    (roundsD R (cl, τ)).after l = some (.ret (cl', rs)) ∧ rs.length = τ.length + R
  | 0, τ, cl, l, rs, cl', h => by
      obtain ⟨rfl, he⟩ := after_ret_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, by simp⟩
  | R + 1, τ, cl, l, rs, cl', h => by
      obtain ⟨c0, l0, l1, rfl, hc0, h1⟩ := after_bind_ret' h
      obtain ⟨c2, l2, l3, rfl, hc2, h2⟩ := after_bind_ret' h1
      obtain ⟨v, l4, l5, rfl, hv, h3⟩ := after_bind_ret' h2
      have hrec := after_scLoopP_to_roundsD R (τ ++ [v.getD 0 0]) (Whir.roundPoly cl c0 c2 (v.getD 0 0)) h3
      have hread2 : (Whir.readFs Whir.chalE2 2).after (l0 ++ l2) = some (.ret [c0, c2]) := by
        show (Whir.readF Whir.chalE2 >>= fun x =>
          (Whir.readF Whir.chalE2 >>= fun y =>
            (pure [] : VerifierProgram (List E2)) >>= fun rest => pure (y :: rest)) >>=
          fun rest => pure (x :: rest)).after (l0 ++ l2) = some (.ret [c0, c2])
        rw [after_bind_app hc0 l2]
        rw [← List.append_nil l2, after_bind_app
          (by rw [← List.append_nil l2, after_bind_app hc2 []]; rfl) []]
        rfl
      have hround : (roundD (cl, τ)).after ((l0 ++ l2) ++ l4) =
          some (.ret (Whir.roundPoly cl c0 c2 (v.getD 0 0), τ ++ [v.getD 0 0])) := by
        unfold roundD
        rw [after_bind_app hread2 l4]
        rw [← List.append_nil l4, after_bind_app hv []]
        simp only [VerifierProgram.after, Option.some.injEq]
        rw [roundPoly_eq_roundD]; rfl
      refine ⟨?_, ?_⟩
      · rw [roundsD, ← List.append_assoc, ← List.append_assoc, after_bind_app hround l5]
        exact hrec.1
      · rw [hrec.2, List.length_append, List.length_singleton]; omega

private theorem list_sum_zipWith_eq {α β γ : Type*} [AddCommMonoid γ] (f : α → β → γ)
    (a : List α) (b : List β) (da : α) (db : β) (hab : a.length = b.length) :
    (List.zipWith f a b).sum = ∑ i ∈ Finset.range a.length, f (a.getD i da) (b.getD i db) := by
  induction a generalizing b with
  | nil => cases b <;> simp at hab ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      simp only [List.length_cons] at hab
      rw [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_zero, ih ys (Nat.succ.inj hab), add_comm]
      congr 1

private theorem eqMid15_eq_r58 {rs : List E2} (hrs : rs.length = 13) :
    (eqKernelF ((rs.drop 4).take 4)).getD 15 0 = r58 rs := by
  have hlen : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop, hrs]; decide
  rw [eqKernelF_getD_eq_eqAt _ 15 (by rw [hlen]; decide)]
  unfold eqAt r58
  rw [hlen, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have g : ∀ j < 4, ((rs.drop 4).take 4).getD j 0 = rs.getD (4 + j) 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getElem_drop,
      ← List.getD_eq_getElem rs 0 (by omega)]
  rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  simp only [show (15 : ℕ).testBit 0 = true by decide,
    show (15 : ℕ).testBit 1 = true by decide,
    show (15 : ℕ).testBit 2 = true by decide,
    show (15 : ℕ).testBit 3 = true by decide, ↓reduceIte]

private theorem pq2Pos_eq_V2pos (qv : List E2) (k : Fin 17) :
    (((V2 bFmt).pos (Whir.gv qv) k : Fin (2 ^ 17)) : ℕ) =
      pq2Pos (kq := 2) (t := 17) 17 7 (fun j => qv.getD j 0) k := by
  show (Whir.posE2 17 7 3 17 (by decide) (by decide) (Whir.gv qv) k : ℕ) = _
  unfold Whir.posE2 pq2Pos
  have hj : k.val / 7 < 3 := by omega
  simp only [hj, ↓reduceDIte, Whir.gv, Whir.e2Nat]
  rw [← pow_mul]

private theorem unpackB32K_getD_odd : ∀ (rv : List K) (k : ℕ), k < rv.length →
    (unpackB32K rv).getD (2 * k + 1) 0 = unpackHiK (rv.getD k 0)
  | [], k, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rv, k + 1, hk => by
    have ih := unpackB32K_getD_odd rv k (by simpa using hk)
    simpa [unpackB32K, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using ih

private theorem respOKD_of_g511 (rv : List K) (hlen : rv.length = 256)
    (h511 : (unpackB32K rv).getD 511 0 = 0) : respOKD rv = true := by
  unfold respOKD
  rw [decide_eq_true_iff]
  have h := unpackB32K_getD_odd rv 255 (by omega)
  rw [← h, h511]

private theorem whatE_len : ∀ (n : ℕ) (rs : List K) (w : E2), n ≤ rs.length → (whatE rs w n).length = n
  | 0, _, _, _ => by rw [whatE]; rfl
  | n + 1, [], _, h => absurd h (by simp)
  | n + 1, _ :: rs, w, h => by simp [whatE, whatE_len n rs _ (by simpa using h)]

private theorem novelEGo_len : ∀ (vs b : List E2), (novelEGo b vs).length = b.length * 2 ^ vs.length
  | [], b => by simp [novelEGo]
  | v :: vs, b => by
    rw [novelEGo, novelEGo_len vs, List.length_append, List.length_map, List.length_cons, pow_succ]; ring

private theorem afterRequirement {c : Prop} [Decidable c] (hc : c)
    {β : Type} {f : Unit → VerifierProgram β} {evs : List Ev} :
    (VerifierProgram.require c >>= f).after evs = (f ()).after evs := by
  simpa only [List.nil_append] using after_bind_app (f := f) (after_require_nil hc) evs

/-- **Construct the `PQ2Smp` bundle corresponding to `TailOutPQ`'s `(s, v)`.** -/
def smpOf (s : Fin 160 → E2) (v : List E2) : PQ2Smp where
  xi := List.ofFn fun j : Fin 80 => s ⟨2 * j.val, by omega⟩
  alpha := List.ofFn fun j : Fin 80 => s ⟨2 * j.val + 1, by omega⟩
  v := v

/-- **Pure `VerifierProgram.after` bridge**: if `pq2FinP` returns `true` on event trace `evs`,
then `finPQP chalE2 (V2 bFmt)` returns `true` on the exact same trace `evs`. -/
theorem after_finPQP_of_pq2FinP (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4))
    (hMA : Whir.MA 13 w.2) (σ : E2) (s : Fin 160 → E2) (v : List E2)
    (hsmp : smpOKD s = true) (evs : List Ev)
    (h : (pq2FinP 2 6 4 17 2 w.2 (smpOf s v) σ).after evs = some (.ret true)) :
    (finPQP Whir.chalE2 (V2 bFmt) w σ s v).after evs = some (.ret true) := by
  unfold pq2FinP at h
  obtain ⟨⟨rs, cl⟩, l_sc, r1, rfl, h_sc, h1⟩ := after_bind_ret' h
  obtain ⟨hv, l_h, r2, rfl, h_h, h2⟩ := after_bind_ret' h1
  obtain ⟨zv, l_z, r3, rfl, h_z, h3⟩ := after_bind_ret' h2
  obtain ⟨vv, l_v, r4, rfl, h_v, h4⟩ := after_bind_ret' h3
  obtain ⟨γv, l_g, r5, rfl, h_g, h5⟩ := after_bind_ret' h4
  obtain ⟨rv, l_k, r6, rfl, h_k, h6⟩ := after_bind_ret' h5
  obtain ⟨_, l_s, r7, rfl, h_s, h7⟩ := after_bind_ret' h6
  obtain ⟨qv, l_q, r8, rfl, h_q, h8⟩ := after_bind_ret' h7
  obtain ⟨rows, l_o, r9, rfl, h_o, h9⟩ := after_bind_ret' h8
  obtain ⟨rfl, hdec⟩ := after_ret_iff.mp h9
  have hok : pq2FinOK w.2 (smpOf s v) rs cl hv (zv.getD 0 0) vv
      ((List.range 80).map fun t => γv.getD t 0)
      ((List.range 16).map fun j => γv.getD (80 + j) 0)
      rv (pq2Pos (kq := 2) (t := 17) 17 7 (fun j => qv.getD j 0)) rows :=
    @of_decide_eq_true _ (Classical.propDecidable _) hdec
  obtain ⟨h_rd, hrs13⟩ := after_scLoopP_to_roundsD 13 [] σ h_sc
  simp only [List.length_nil, Nat.zero_add] at hrs13
  have hhv32 : hv.length = 32 := after_readFs_len 32 h_h
  have hvv15 : vv.length = 15 := after_readFs_len 15 h_v
  have hrv256 : rv.length = 256 := after_kReads_len 256 h_k
  -- 1. Check innerD terminal condition
  have h_eqHi_len : (eqKernelF (rs.drop 8)).length = 32 := by
    rw [eqKernelF_length, List.length_drop, hrs13]; decide
  have h_hEqHi : (List.zipWith (· * ·) hv (eqKernelF (rs.drop 8))).sum =
      ∑ c ∈ Finset.range 32, eqAt (rs.drop 8) c * hv.getD c 0 := by
    rw [list_sum_zipWith_eq _ hv (eqKernelF (rs.drop 8)) 0 0 (by omega), hhv32]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc32 : c < 32 := Finset.mem_range.mp hc
    rw [eqKernelF_getD_eq_eqAt (rs.drop 8) c (by rw [List.length_drop, hrs13]; omega), mul_comm]
  have h_req1 : cl = wTil w.2 rs * ∑ c ∈ Finset.range 32, eqAt (rs.drop 8) c * hv.getD c 0 := by
    rw [wTil_of_MA hMA hrs13, ← h_hEqHi]
    exact hok.2.1.1.symm
  -- 2. Check ζ.im ≠ 0
  have h_req2 : (Whir.gv (k := 1) zv 0).im ≠ 0 := hok.1.2
  -- 3. Check r58 rs ≠ 0
  have h_req3 : r58 rs ≠ 0 := by
    rw [← eqMid15_eq_r58 hrs13]
    exact hok.2.1.2
  -- 4. Check v15 equality
  have h_xp_len : (xPrimeE (zv.getD 0 0)).length = 32 := by
    unfold xPrimeE novelE
    rw [novelEGo_len, whatE_len 5 _ _ (by decide)]
    decide
  have h_hx : (List.zipWith (· * ·) hv (xPrimeE (zv.getD 0 0))).sum = hAt hv (zv.getD 0 0) := by
    unfold hAt
    rw [list_sum_zipWith_eq _ hv (xPrimeE (zv.getD 0 0)) 0 0 (by omega), hhv32]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [xPrimeE_eq_Xp (Finset.mem_range.mp hc)]
  have h_mid4 : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop, hrs13]; decide
  have h_mid_len : ((eqKernelF ((rs.drop 4).take 4)).take 15).length = 15 := by
    rw [List.length_take, eqKernelF_length, h_mid4]; decide
  have h_vmid : (List.zipWith (· * ·) vv ((eqKernelF ((rs.drop 4).take 4)).take 15)).sum =
      ∑ u ∈ Finset.range 15, eqAt ((rs.drop 4).take 4) u * vv.getD u 0 := by
    rw [list_sum_zipWith_eq _ vv _ 0 0 (by omega), hvv15]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu15 : u < 15 := Finset.mem_range.mp hu
    have htk : ((eqKernelF ((rs.drop 4).take 4)).take 15).getD u 0 =
        (eqKernelF ((rs.drop 4).take 4)).getD u 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take,
        ← List.getD_eq_getElem _ _ (by rw [eqKernelF_length, h_mid4]; omega)]
    rw [htk, eqKernelF_getD_eq_eqAt _ u (by rw [h_mid4]; omega), mul_comm]
  have h_v15 : ((List.zipWith (· * ·) hv (xPrimeE (zv.getD 0 0))).sum +
      (List.zipWith (· * ·) vv ((eqKernelF ((rs.drop 4).take 4)).take 15)).sum) *
      ((eqKernelF ((rs.drop 4).take 4)).getD 15 0)⁻¹ = v15 rs hv vv (zv.getD 0 0) := by
    unfold v15
    rw [h_hx, h_vmid, eqMid15_eq_r58 hrs13, div_eq_mul_inv]
  -- 5. Build innerD run
  set bo : OutD := ⟨rs, hv, Whir.gv (k := 1) zv 0, vv ++ [v15 rs hv vv (Whir.gv (k := 1) zv 0)]⟩
  have h_inner : (innerD w σ s v).after (l_sc ++ (l_h ++ (l_z ++ l_v))) = some (.ret bo) := by
    unfold innerD
    rw [after_bind_app h_rd,
      after_bind_app h_h,
      afterRequirement h_req1,
      after_bind_app h_z,
      afterRequirement h_req2,
      ← List.append_nil l_v, after_bind_app h_v,
      afterRequirement h_req3]
    rfl
  -- 6. Check respOKD rv = true and all 17 queries
  have h_respOk : respOKD rv = true := respOKD_of_g511 rv hrv256 hok.2.2.1
  have h_pos_list : (List.ofFn fun k : Fin 17 => (((V2 bFmt).pos (Whir.gv qv) k : Fin (2 ^ 17)) : ℕ)) =
      List.ofFn (pq2Pos (kq := 2) (t := 17) 17 7 (fun j => qv.getD j 0)) :=
    congrArg List.ofFn (funext (pq2Pos_eq_V2pos qv))
  have h_allQ : ∀ q : Fin 17,
      pvD bFmt s v bo (Whir.gv γv) ((V2 bFmt).pos (Whir.gv qv)) rows q =
        (RespD rv).eval ((N2 bFmt).dom ((V2 bFmt).pos (Whir.gv qv) q)) := by
    intro q
    have hiff := termCheck_iff_gEAtE s v bo (Whir.gv γv) bo.V rv ((V2 bFmt).pos (Whir.gv qv)) rows q
      hsmp h_req2 (by simp [bo, hrs13]) (by simp [bo, hvv15]) (fun _ _ => rfl) hrv256 h_respOk
    refine hiff.mpr ?_
    have hq := (hok.2.2.2 q).2.2
    have hg0 : (List.ofFn fun j : Fin 16 => Whir.gv (k := 96) γv ⟨80 + j.val, by omega⟩) =
        (List.range 16).map fun j => γv.getD (80 + j) 0 := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
      intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Whir.gv]
    have hgt : (List.ofFn fun j : Fin 80 => Whir.gv (k := 96) γv ⟨j.val, by omega⟩) =
        (List.range 80).map fun t => γv.getD t 0 := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
      intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Whir.gv]
    have hrow : Whir.rowAt rows q = rows.getD q.val [] := rfl
    rw [hg0, hgt, hrow, pq2Pos_eq_V2pos qv q]
    show tauE2 (gEAtE _ _ _ (smpOf s v).v (smpOf s v).alpha (smpOf s v).xi _ _ _ _ _) = _
    have hboV : bo.V = vv ++ [((List.zipWith (· * ·) hv (xPrimeE (zv.getD 0 0))).sum +
        (List.zipWith (· * ·) vv ((eqKernelF ((rs.drop 4).take 4)).take 15)).sum) *
        ((eqKernelF ((rs.drop 4).take 4)).getD 15 0)⁻¹] := by
      simp only [bo, Whir.gv, Fin.val_zero, h_v15]
    rw [hboV]
    exact hq
  -- 7. Build termPQ run and compose with innerD
  have h_term : (termPQ Whir.chalE2 (V2 bFmt) s v bo).after
      (l_g ++ (l_k ++ (l_s ++ (l_q ++ l_o)))) = some (.ret true) := by
    unfold termPQ
    change (Whir.chalE2.grp 4 95 >>= fun γv => Lvm6.K.kReads 256 >>= fun rv =>
      VerifierProgram.require (respOKD rv = true) >>= fun _ => Whir.chalE2.sep >>= fun _ =>
      Whir.chalE2.grp 17 2 >>= fun qv =>
      VerifierProgram.queryOpenings 2 (List.ofFn fun k : Fin 17 => (((V2 bFmt).pos (Whir.gv qv) k : Fin (2 ^ 17)) : ℕ)) >>= fun rows =>
      if ∀ k, pvD bFmt s v bo (Whir.gv γv) ((V2 bFmt).pos (Whir.gv qv)) rows k =
          (RespD rv).eval ((N2 bFmt).dom ((V2 bFmt).pos (Whir.gv qv) k)) then pure true else VerifierProgram.fail).after
      (l_g ++ (l_k ++ (l_s ++ (l_q ++ l_o)))) = some (.ret true)
    rw [after_bind_app h_g,
      after_bind_app h_k,
      afterRequirement h_respOk,
      after_bind_app h_s,
      after_bind_app h_q,
      ← List.append_nil l_o, h_pos_list,
      after_bind_app h_o]
    simp only [h_allQ]
    rfl
  unfold finPQP
  change (innerD w σ s v >>= fun b => termPQ Whir.chalE2 (V2 bFmt) s v b).after _ = some (.ret true)
  have hassoc : l_sc ++ (l_h ++ (l_z ++ (l_v ++ (l_g ++ (l_k ++ (l_s ++ (l_q ++ (l_o ++ [])))))))) =
      (l_sc ++ (l_h ++ (l_z ++ l_v))) ++ (l_g ++ (l_k ++ (l_s ++ (l_q ++ l_o)))) := by
    simp only [List.append_assoc, List.append_nil]
  rw [hassoc, after_bind_app h_inner]
  exact h_term

end Lvm6.Node2.EV.CCHar
