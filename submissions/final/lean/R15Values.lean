-- H19 sparse CC port of #140 Lvm6QCVals, Lvm6QCFinV, Lvm6NodeBuildF and G3R24CC.
import R15Sparse
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm.Typed
open Lvm6.QC Lvm6.BF Lvm6.Node.Dep
variable {c : Ctx} {M : Mem}

noncomputable def valOf14 (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K)
    (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (Whir.H19.laneRow zz row) 0 +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum

theorem valsE14_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    Whir.H19.valsE zz h ℓ κ hh rs hi ps rows k =
      valOf14 rs zz ℓ κ hi (K.ofBits (ps k)) (Whir.rowAt rows k) := by
  rw [Whir.H19.valsE, valOf14, CharTwo.sub_eq_add, domE_apply,
    foldRowE_nat _ ℓ rs (Whir.H19.laneRow zz (Whir.rowAt rows k)), bitsToNat_lane0, eval_highF]

def valAtW14 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG14 z ⟨pc, z.re⟩ ℓ rc (sparseLanes zz z ℓ r) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

theorem hs_valAtW14 {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAtW14 z one k zz ℓ κ rc hi pc r) fun o ↦
      (ev2 M o.1, o.2.map (ev2 M)) = (valOf14 rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)),
        (List.range (max (κ + 1) ℓ)).map fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG14 hz _ ℓ rc rs hrep _ (Whir.H19.laneRow zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_bind (hs2_add fv hv) fun o ho ↦ hs_pure ?_
  · exact sparseLanes_ok hz zz ℓ r s hs
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    refine Prod.ext ?_ hnws
    show ev2 M o = _
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

/-- **The value gadget with `Ŵ` cells**: CCV's prelude, then one `valAtW14` instance per position. -/
def valsGenW14 (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAtW14 e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- **`ValsWAt` for W1's mid-level values**, `Ŵ_i` for `i < max (κ + 1) ℓ`. -/
theorem valsGenW14_ok (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (Whir.H19.valsE zz h ℓ κ hh rs) (max (κ + 1) ℓ) (valsGenW14 zz h ℓ κ rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_bind (hs_mapB2 _ (fun k ↦ (valOf14 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
      ((rows.getD k []).map (lw M)), (List.range (max (κ + 1) ℓ)).map fun i ↦
        algebraMap K E2 (normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o ↦ (ev2 M o.1, o.2.map (ev2 M)))
    (fun k ↦ hs_valAtW14 hz hone e.2.2 zz ℓ κ hk hrep hi _ _) _) fun prs hprs ↦ hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k ↦
        valOf14 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate)) ((rows.getD k []).map (lw M)) := by
      have := congrArg (List.map Prod.fst) hprs
      rw [List.map_map, List.map_map] at this
      rw [List.map_map]
      exact this
    have hlen : ps.length = t := by simpa [QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem
    · simp [hlen]
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e := congrArg (fun l ↦ l[k]?) hp
      simp only [QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some] at e
      simp only [hk', ↓reduceDIte] at e
      exact Option.some.inj e
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [valsE14_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 1
    show _ = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this
    rw [List.map_map, ← map_range_getD _ ps gate]
    exact this

theorem rep_valAtW14 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Rep (valAtWF14 z one k zz ℓ κ rc hi pc r) (valAtW14 z one k zz ℓ κ rc hi pc r) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_foldG14 _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

theorem rep_valsGenW14 (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) :
    Rep (valsGenWF14 zz h ℓ κ rc hi ps rows gate) (valsGenW14 zz h ℓ κ rc hi ps rows gate) :=
  rep_bind (rep_valsPre _ _ _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_valAtW14 _ _ _ _ _ _ _ _ _ _) _) fun _ ↦
    rep_pure _


#print axioms hs_valAtW14
#print axioms valsGenW14_ok
#print axioms rep_valAtW14
#print axioms rep_valsGenW14
end Lvm6.Node.R14
