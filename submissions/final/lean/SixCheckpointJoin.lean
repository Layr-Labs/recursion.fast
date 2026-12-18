import SixCheckpointCarry

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

open Classical in
noncomputable def layerOneSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : AccRider β) (states : β → States) (h : ℕ) (hh : h + 3 = 16)
    (cl : KClaim E2) (hs : ClaimShapeB h cl) (oldHosts point25 : List E2)
    (hh25 : oldHosts.length = 25) (hp25 : point25.length = 25) (carry accMul : E2)
    (ht : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + T ≤ εS) :
    Spec (layer1A ar.phi h cl carry accMul ar.lam point25)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧
        ZeroOnF (rd.δ q) cl.point 21 ∧ carry = accMul * ar.P q (oldHosts.map some) point25 ∧ R q))
      (fun out hist ↦ ne01 cl.point ∧ ClaimShapeB h out.1 ∧ out.2.1.1.length = 21 ∧
        out.2.1.2.2.length = 4 ∧ out.2.2.2.2.2.1.length = 5 ∧ out.2.2.2.2.2.2.length = 43 ∧
        Doomed C (fun q ↦ ClaimTrueB (states q) h out.1 ∧ out.2.2.1 =
          out.2.2.2.1 * rd.wPl out.2.1.2.1 out.2.1.1 q out.2.1.2.2 + out.2.2.2.2.1 *
            Tree.mle (ar.leaf q ((oldHosts ++ cl.point).map some ++ [none, none])
              out.2.2.2.2.2.2) 5 out.2.2.2.2.2.1 ∧ R q) hist) εS 0 T := by
  let Old := fun q ↦ carry = accMul * ar.P q (oldHosts.map some) point25
  have hp := hs.1.trans hh
  unfold layer1A
  refine (Spec.require (T := 0) (Post := fun _ hist ↦ ne01 cl.point ∧
      Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧
        ZeroOnF (rd.δ q) cl.point 21 ∧ Old q ∧ R q) hist) fun _ hd hn ↦ ⟨hn, hd⟩).bind' fun _ ↦ ?_
  by_cases hn : ne01 cl.point
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((zeroMoreSpec (T := 0) hst hcard (g := gC1) (by norm_num) rd.δ
      (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧ Old q ∧ R q) cl.point (n := 21) (m := 4)
      (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hc, hk, hr⟩ ↦ ⟨hc, hz, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tau ↦ ?_
  by_cases htau : tau.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ htau hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h21 : (cl.point ++ tau).length = 21 := by simp [hp, htau]
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 1 cl) 0
      (fun q ↦ FPB (states q) h cl.weights cl.point []) (fun q ↦ rd.zEq (cl.point ++ tau) q [])
      (fun q ↦ Old q ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc, hz, hk, hr⟩ ↦
      ⟨(rd.zEq_nil_iff _ h21 q).1 hz.symm, claimTrueB_of_iota (states q) 1 h cl hs.1 hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mu ↦ ?_
  let hostZ := fun q pre ↦ FPB (states q) h cl.weights cl.point pre + mu * rd.zEq (cl.point ++ tau) q pre
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 1 cl) carry
      (fun q ↦ hostZ q []) (fun q ↦ accMul * ar.P q (oldHosts.map some) point25) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦ ⟨JoinsTo.of_zero hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  let m := join * accMul
  let ms41 := (oldHosts ++ cl.point).map some
  let ms43 := ms41 ++ [none, none]
  have hm41 : ms41.length = 41 := by simp [ms41, hp, hh25]
  have hm43 : ms43.length = 43 := by simp [ms43, hm41]
  have eqHost := ((EqFamilyF.mono (FPB_eqFamily h cl.weights states cl.point hs.1) (by norm_num : 2 ≤ 3)).addMul
      (rd.zEq_eqFamily_take cl.point tau h21) (by norm_num) mu).addMul
      (ar.toMixRider.eqFamily (oldHosts.map some) point25 cl.point (by simp [hh25, hp25])
        (by rw [hp, hp25]; norm_num) hn) (by norm_num) m
  refine ((packGNSpec (T := 0) hst hcard R eqHost (by norm_num) (g := gC3) (by norm_num)
      errG_c3 cl.point [] (cl.value + iotaSB h 1 cl + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      simpa only [m, ar.toMixRider.eq_nil, mul_assoc] using hv), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hvh := hvp.trans hh.symm
  let pt41 := point25 ++ vp.2
  have hpt41 : pt41.length = 41 := by simp [pt41, hp25, hvp]
  let host := fun q pre ↦ hostA states h cl.weights vp.2 q pre
  let hostZero := fun q pre ↦ host q pre + mu * WeightedFamily.zRound rd tau vp.2 q pre
  have zF : PlainFamilyF (fun q acc ↦ WeightedFamily.zRound rd tau vp.2 q acc) 2 5 := by
    have := zRound_family rd tau vp.2
    rwa [htau] at this
  have hostZeroF := ((hostA_plain states h cl.weights vp.2).le (by norm_num : 5 ≤ 9)).addMul
    zF le_rfl le_rfl mu
  have pairF := (hostZeroF.le (by norm_num : 2 ≤ 5)).addMul
    (ar.toMixRider.plainFamily ms41 pt41 2 (hm41.trans hpt41.symm) (by rw [hpt41]))
    (by norm_num) le_rfl m
  refine ((sumcheckGSpec (T := 0) hst hcard R pairF (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, hostA_nil, List.nil_append, FPB_full _ _ _ _ _ hs.1 hvh,
        zRound_start rd cl.point tau vp.2 hp htau hvp q, ar.toMixRider.pl_nil,
        ar.toMixRider.eq_full _ _ _ q (hvp.trans hp.symm)]
      simp [ms41, pt41], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun two ↦ ?_
  by_cases h2 : two.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h2 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt43 := pt41 ++ two.1
  have hpt43 : pt43.length = 43 := by simp [pt43, hpt41, h2]
  let leaf := fun q ↦ ar.leaf q ms43 pt43
  refine ((accEndSpecA (T := 0) hst hcard ar rfl rfl m ms43 pt43 hm43 hpt43 two.2
      (fun q ↦ hostZero q two.1) R εS_lt_one (grp_le (by unfold grpEps epsS; norm_num)) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.nil_append, h2, List.replicate_succ, List.replicate_zero] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun ae ↦ ?_
  by_cases hz3 : ae.2.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have threeF := (hostZeroF.shift two.1).addMul (treeRound_family leaf 3 ae.2.1)
    le_rfl (by omega) ae.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R threeF (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 3 [] ae.1 (by simp [h2])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, treeRound_nil leaf (by norm_num) hz3] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun three ↦ ?_
  by_cases h3 : three.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let five := two.1 ++ three.1
  have h5 : five.length = 5 := by simp [five, h2, h3]
  cases hwarp : WeightedFamily.warp tau five with
  | none => exact Spec.fail
  | some val =>
  obtain ⟨zs, x5⟩ := val
  have hx5 : x5.length = 5 := (WeightedFamily.warp_lengths hwarp).2.trans htau
  let xs := vp.2 ++ x5
  have hxs : xs.length = 21 := by simp [xs, hvp, hx5]
  let tr := fun q ↦ ae.2.2 * WeightedFamily.treeRound leaf 3 ae.2.1 q three.1
  refine ((e2ReadsSpec (T := 0) hst (fun q ↦ three.2 = hostZero q five + tr q ∧ R q) zero_le 2).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc : abc.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let removed := three.2 + mu * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0))
  refine ((batch3Spec (T := 0) hst hcard (g := gC2) (by norm_num) abc habc
      (fun q ↦ rd.vals q xs) (fun q ↦ rd.vlen q _) (fun q ↦ removed = host q five + tr q ∧ R q)
      errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, heq, hr⟩ ↦ ⟨by
      dsimp only [hostZero]
      rw [WeightedFamily.zRound_full rd tau vp.2 five x5 zs q hvp htau hwarp, ← hv]
      unfold removed at heq
      rw [split_add heq.symm]
      unfold Ty.zfinE
      ring, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun gamma ↦ ?_
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) removed
      (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
      (fun q ↦ host q five + tr q) (fun q ↦ rd.wPl gamma xs q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hwire, hr⟩ ↦ ⟨by rw [← rd.wPl_nil gamma _ hxs q]; exact hwire, hc, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wireMul ↦ ?_
  let combined := removed + wireMul * (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
  let rest := fun q ↦ host q five + wireMul * rd.wPl gamma xs q []
  refine ((WeightedFamily.treeEndWSpec (T := 0) hst hcard ae.2.2 ae.2.1 three.1 combined leaf 3 h3 rest R
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      change combined = _; rw [hv]; ring), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun te ↦ ?_
  by_cases hz4 : te.2.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have fourF := ((((hostA_plain states h cl.weights vp.2).shift five).le (N' := 4) (by omega)).addMul
    (rd.wPl_plainFamily gamma xs) (by norm_num) (by norm_num) wireMul).addMul
    (treeRound_family leaf 4 te.2.1) le_rfl (by omega) te.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R fourF (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 4 [] te.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, treeRound_nil leaf (by norm_num) hz4] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun four ↦ ?_
  by_cases h4 : four.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h9 : (five ++ four.1).length = 9 := by simp [h5, h4]
  let wire := fun q ↦ wireMul * rd.wPl gamma xs q four.1
  let carried := fun q ↦ wire q + te.2.2 * WeightedFamily.treeRound leaf 4 te.2.1 q four.1
  refine ((positionCarrySpec (T := 0) hst hcard R states carried h cl.weights (five ++ four.1) vp.2 hvh
      four.2 errG_c4_2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, ← hostA_full states h cl.weights vp.2 q h9]
      simp only [carried, wire, List.nil_append, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
  by_cases hshape : ClaimShapeB h tail.1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hshape hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((WeightedFamily.treeEndWSpec (T := T) hst hcard te.2.2 te.2.1 four.1 tail.2 leaf 4 h4 wire
    (fun q ↦ ClaimTrueB (states q) h tail.1 ∧ R q) ht).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc, hk, hr⟩ ↦ ⟨hk, hc, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tb ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hn, by assumption, by simpa [xs] using hxs, h4, hd.1, hpt43,
    Doomed.mono hd.2 fun q ⟨hk, hc, hr⟩ ↦ ⟨hc, hk, hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six
