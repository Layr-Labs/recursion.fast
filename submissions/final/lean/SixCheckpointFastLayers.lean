import Lvm6KMultiTwB
import SixCheckpointExit

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Finset
theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]
theorem iotaVal (h step : ℕ) (c : LClaim) :
    c.dec.value + iotaSB h step c.dec = FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
  have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
  rw [hiota, toE2_add', LClaim.dec]
  congr 1
  rw [← coe_tE, map_iotaGB]
  congr 1
  funext x
  exact (toE2_rc c.W x).symm
private theorem powMap : rhoPowFE2.map FE2.toE2 = (rhoPowF : List E2) := map_rhoPowFE2

private theorem invMap : FE2.toE2 cPowInvFE2 = (cPowInvF : E2) := toE2_cPowInvFE2

theorem tw_guardT {α β : Type} {R : ByteArray → β → α → Prop} (c : Prop) [Decidable c] (fc : Bool)
    (hc : c ↔ fc = true) {k : VerifierProgram α} {fk : VF β} (hk : Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none

/-- `Ride.ne01` in the word field. -/
def ne01F (l : List FE2) : Bool := l.all fun τ => !(τ == 0) && !(τ == 1)

theorem ne01F_iff (l : List FE2) : ne01 (l.map FE2.toE2) ↔ ne01F l = true := by
  simp only [ne01, ne01F, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.all_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  refine forall₂_congr fun τ _ => ?_
  rw [← toE2_zero', ← toE2_one', FE2.toE2_injective.eq_iff, FE2.toE2_injective.eq_iff]

/-- `Ride.mle8` in the word field. -/
def mle8F (n z : List FE2) : FE2 := ∑ j ∈ range 8, eqAtF z j * n.getD j 0

theorem toE2_mle8F (n z : List FE2) : FE2.toE2 (mle8F n z) = mle8 (n.map FE2.toE2) (z.map FE2.toE2) := by
  simp only [mle8F, mle8, ← coe_tE, map_sum, map_mul, map_eqAtF, map_getD]

/-- The decoding of a boundary program's value: the claim, a point, a scalar. -/
def aeD (r : FE2 × List FE2 × FE2) : E2 × List E2 × E2 := (FE2.toE2 r.1, r.2.1.map FE2.toE2, FE2.toE2 r.2.2)

/-- Fast `accEnd` (`phiF` evaluates `phi`): `E(8)` (the nodes), the node point (`G(2) D(2)`), `σ_A`. -/
def fAccEnd (phiF : List FE2 → FE2) (lam m : FE2) (pt : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  VF.bind (fE2Reads 8) fun n => VF.bind (fGPoint gC2 2) fun z => VF.bind (fE2Sample gC1) fun σ =>
  VF.pure (V + m * (phiF pt * (n.getD 0 0 * n.getD 2 0 * n.getD 4 0 * n.getD 6 0 +
      lam * (n.getD 1 0 * n.getD 3 0 * n.getD 5 0 * n.getD 7 0))) + σ * mle8F n z, z, σ)

theorem tw_accEnd (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, FE2.toE2 (phiF p) = phi (p.map FE2.toE2)) (lam m : FE2) (pt : List FE2) (V : FE2)
    (lamE mE : E2) (ptE : List E2) (VE : E2) (hl : lamE = FE2.toE2 lam) (hm : mE = FE2.toE2 m)
    (hpt : ptE = pt.map FE2.toE2) (hV : VE = FE2.toE2 V) :
    TwinP (fun r => r.2.1.length = 3) aeD (accEnd phi lamE mE ptE VE) (fAccEnd phiF lam m pt V) := by
  subst hl hm hpt hV
  unfold accEnd fAccEnd
  exact tw_bindG (tw_e2Reads 8) fun n => twP_bind (tw_gPointL gC2 2) fun z hz =>
    tw_bindG (tw_e2Sample gC1) fun σ => twP_pure (by
      simp only [aeD, toE2_add', toE2_mul', toE2_getD, hphi, toE2_mle8F]) hz

/-- Fast `treeEnd`: `E(2)` (`t_0, t_1`), `ρ'`, `σ`. -/
def fTreeEnd (m : FE2) (z s : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' => VF.bind (fE2Sample gC1) fun σ =>
  VF.pure (V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)) +
    σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0), s ++ [ρ'], σ)

theorem tw_treeEnd (m : FE2) (z s : List FE2) (V : FE2) (mE : E2) (zE sE : List E2) (VE : E2)
    (hm : mE = FE2.toE2 m) (hz : zE = z.map FE2.toE2) (hs : sE = s.map FE2.toE2) (hV : VE = FE2.toE2 V) :
    TwinF aeD (treeEnd mE zE sE VE) (fTreeEnd m z s V) := by
  subst hm hz hs hV
  unfold treeEnd fTreeEnd
  exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' => tw_bind (tw_e2Sample gC1) fun σ =>
    tw_pure (by simp only [aeD, toE2_add', toE2_mul', toE2_getD, toE2_eqEvalF, toE2_one', List.map_append,
      List.map_cons, List.map_nil])

/-- The decoding of `treeLast`'s value: the claim, the leaf point, the leaf value. -/
abbrev tlD := aeD

/-- Fast `treeLast`: `E(2)` (`t_0, t_1`), `ρ'`; the leaf claim's point and value. -/
def fTreeLast (m : FE2) (z s : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' =>
  VF.pure (V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)), s ++ [ρ'],
    (1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)

theorem tw_treeLast (m : FE2) (z s : List FE2) (V : FE2) (mE : E2) (zE sE : List E2) (VE : E2)
    (hm : mE = FE2.toE2 m) (hz : zE = z.map FE2.toE2) (hs : sE = s.map FE2.toE2) (hV : VE = FE2.toE2 V) :
    TwinF aeD (treeLast mE zE sE VE) (fTreeLast m z s V) := by
  subst hm hz hs hV
  unfold treeLast fTreeLast
  exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' =>
    tw_pure (by simp only [aeD, toE2_add', toE2_mul', toE2_getD, toE2_eqEvalF, toE2_one', List.map_append,
      List.map_cons, List.map_nil])

/-- The decoding of `layer0A`'s value: `c1`, `K0`, `m0`, `λ`, `g9`. -/
def l0AD (r : LClaim × FE2 × FE2 × FE2 × List FE2) : KClaim E2 × E2 × E2 × E2 × List E2 :=
  (r.1.dec, FE2.toE2 r.2.1, FE2.toE2 r.2.2.1, FE2.toE2 r.2.2.2.1, r.2.2.2.2.map FE2.toE2)

private def firstTail (rx point : List FE2) (lv : List FE2 × FE2) :=
  fLayerTailRB (eqArrB 3 rx) point lv

private theorem firstTail_eq (rx point : List FE2) (lv : List FE2 × FE2) :
    firstTail rx point lv = fLayerTailR (eqAtF rx) point lv :=
  fLayerTailRB_eq _ _ (fun k hk => eqArrB_getD (n := 3) rx (by omega)) _ _

private def layerWeights (w : WRep) (p : List FE2) :=
  dot5B w (z6 p) (eqKernelAFB (z6 p)) (eqKernelAFB (p.drop 6))

private theorem layerWeights_at (w : WRep) (p : List FE2) {k : ℕ} (hk : k < 5) :
    (layerWeights w p).getD k 0 =
      w.dot (z6 p) (eqKernelAF (z6 p)) (laneYArr (eqKernelAF (p.drop 6)) k) := by
  rw [layerWeights, dot5B_getD _ _ _ _ hk, eqKernelAFB_eq, eqKernelAFB_eq]

private def rideTail (w : WRep) (point : List FE2) (lv : List FE2 × FE2) :=
  fLayerTailRB (layerWeights w lv.1) point lv

private theorem rideTail_eq (w : WRep) (point : List FE2) (lv : List FE2 × FE2) :
    rideTail w point lv = fLayerTailR (fun k =>
      w.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneYArr (eqKernelAF (lv.1.drop 6)) k)) point lv :=
  fLayerTailRB_eq _ _ (fun _ hk => layerWeights_at w lv.1 hk) _ _

def exitTail (w : WRep) (point : List FE2) (lv : List FE2 × FE2) :=
  fLayerTailMulti5B (layerWeights w lv.1) point lv

theorem exitTail_eq (w : WRep) (point : List FE2) (lv : List FE2 × FE2) :
    exitTail w point lv = fLayerTailMulti5 (fun k =>
      w.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneYArr (eqKernelAF (lv.1.drop 6)) k)) point lv :=
  fLayerTailMulti5B_eq _ _ (fun _ hk => layerWeights_at w lv.1 hk) _ _

/-- Fast `layer0A`: layer 0 with the accumulator rider on its 25 equality rounds. -/
def fLayer0A (h : ℕ) (rx ry : List FE2) (c : LClaim) (yA yB : FE2) : VF (LClaim × FE2 × FE2 × FE2 × List FE2) :=
  VF.guard (ne01F c.point && ne01F ry) <|
  VF.bind (fE2Sample gC1) fun lam => VF.bind (fE2Sample gC1) fun ρΦ =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 0 c.point c.W.rc + ρΦ * (yA + lam * yB))) fun vp =>
  VF.bind (fPackRoundsN gC3 (rhoPowFE2 ++ ry) (vp.1 * cPowInvFE2)) fun lv =>
  VF.bind (firstTail rx vp.2 (lv.2, lv.1)) fun t =>
  VF.pure (t.1, t.2, ρΦ * cPowInvFE2, lam, lv.2)

theorem tw_layer0A (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3) (c : LClaim) (yA yB : FE2) :
    TwinP (fun r => r.2.2.2.2.length = 9) l0AD
      (layer0A h (rx.map FE2.toE2) (ry.map FE2.toE2) c.dec (FE2.toE2 yA) (FE2.toE2 yB))
      (fLayer0A h rx ry c yA yB) := by
  unfold layer0A fLayer0A
  simp only [firstTail_eq]
  refine tw_guardT _ _ ?_ ?_
  · rw [Bool.and_eq_true, ← ne01F_iff, ← ne01F_iff]
    rfl
  refine tw_bindG (tw_e2Sample gC1) fun lam => tw_bindG (tw_e2Sample gC1) fun ρΦ =>
    tw_bindG (tw_packRoundsNE gC3 c.point _ _ ?_) fun vp => ?_
  · rw [iotaVal h 0 c]
    simp only [toE2_add', toE2_mul']
  have hpt : (rhoPowFE2 ++ ry).map FE2.toE2 = rhoPowF ++ ry.map FE2.toE2 := by
    rw [List.map_append, powMap]
  have hmul : FE2.toE2 (vp.1 * cPowInvFE2) = (pkD vp).1 * cPowInvF := by
    rw [toE2_mul', invMap]; rfl
  rw [← hpt, ← hmul]
  refine twP_bind (tw_packRoundsNL gC3 (rhoPowFE2 ++ ry) (vp.1 * cPowInvFE2)) fun lv hlv => ?_
  have hlen : lv.2.length = 9 := by rw [hlv, List.length_append, hry]; rfl
  refine tw_bindG (tw_layerTailR (eqAtF rx) (eqAtF (rx.map FE2.toE2)) (fun k _ => (toE2_eqAtF rx k).symm) vp.2
    (lv.2, lv.1) hlen _ _ rfl rfl) fun t => twP_pure ?_ hlen
  simp only [l0AD, tailRD, pkD, toE2_mul', invMap]

/-- The decoding of `layer1A`'s value: `c2`, `(x*, γ, y4)`, `K1`, `ρ_w`, `σ_C`, `z5`, `r`. -/
def l1AD (r : LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, (r.2.1.1.map FE2.toE2, FE2.toE2 r.2.1.2.1, r.2.1.2.2.map FE2.toE2), FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1, r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

/-- Fast `layer1A`: layer 1 with the three riders (the accumulator's last 18 rounds and its end, the zerocheck, the
tree's layers A and B, the wiring's first four rounds). -/
def fLayer1A (phiF : List FE2 → FE2) (h : ℕ) (c : LClaim) (K0 m0 lam : FE2) (pt25 : List FE2) :
    VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.guard (ne01F c.point) <|
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ => VF.bind (fE2Sample gC1) fun ρ1 =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 1 c.point c.W.rc + ρ1 * K0)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 2 none)) fun l2 =>
  VF.bind (fAccEnd phiF lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2) fun ae =>
  VF.bind (fSumcheckB gC3 ae.1 4 (List.replicate 3 none)) fun l3 =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fTreeEnd ae.2.2 ae.2.1 l3.1 (l3.2 +
      μ * (eqEvalF τ' (l2.1 ++ l3.1) * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ * γ * abc.getD 2 0))) fun te =>
  VF.bind (fSumcheckB gC3 te.1 4 (List.replicate 4 none)) fun l4 =>
  VF.bind (rideTail c.W vp.2 (l2.1 ++ l3.1 ++ l4.1, l4.2)) fun t =>
  VF.bind (fTreeEnd te.2.2 te.2.1 l4.1 t.2) fun tb =>
  VF.pure (t.1, (vp.2 ++ (l2.1 ++ l3.1), γ, l4.1), tb.1, ρw, tb.2.2, tb.2.1, pt25 ++ vp.2 ++ l2.1)

theorem tw_layer1A (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, FE2.toE2 (phiF p) = phi (p.map FE2.toE2)) (h : ℕ) (c : LClaim) (K0 m0 lam : FE2)
    (pt25 : List FE2) :
    TwinP (fun r => r.2.1.2.2.length = 4) l1AD
      (layer1A phi h c.dec (FE2.toE2 K0) (FE2.toE2 m0) (FE2.toE2 lam) (pt25.map FE2.toE2))
      (fLayer1A phiF h c K0 m0 lam pt25) := by
  unfold layer1A fLayer1A
  simp only [rideTail_eq, fSumcheckB_eq]
  refine tw_guardT _ _ (ne01F_iff c.point) ?_
  refine tw_bindG (tw_e2Samples gC1 5) fun τ' => tw_bindG (tw_e2Sample gC1) fun μ =>
    tw_bindG (tw_e2Sample gC1) fun ρ1 =>
    tw_bindG (tw_packRoundsNE gC3 c.point _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 2 vp.1) fun l2 hl2 => ?_
  · rw [toE2_add', toE2_mul', ← iotaVal h 1 c]
  refine twP_bind (tw_accEnd phi phiF hphi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 _ _ _ _ rfl ?_ ?_ rfl)
    fun ae _ => ?_
  · rw [toE2_mul']
  · simp only [pkD, scD, List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 4 3 ae.1) fun l3 hl3 =>
    tw_bindG (tw_e2Reads 3) fun abc =>
    tw_bindG (tw_e2Sample gC2) fun γ => tw_bindG (tw_e2Sample gC1) fun ρw => ?_
  dsimp only
  refine tw_bindG (tw_treeEnd ae.2.2 ae.2.1 l3.1 _ _ _ _ _ rfl rfl rfl ?_) fun te => ?_
  · simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_eqEvalF, pow_two, List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 4 4 te.1) fun l4 hl4 => ?_
  have hp : (l2.1 ++ l3.1 ++ l4.1).length = 9 := by
    rw [List.length_append, List.length_append, hl2, hl3, hl4]
  refine tw_bindG (tw_layerTailR _ _ (fun k hk => ?_) vp.2 (l2.1 ++ l3.1 ++ l4.1, l4.2) hp _ _ rfl ?_) fun t => ?_
  · dsimp only [scD]
    rw [← List.map_append, ← List.map_append]
    exact wt5_dot c _ hp hk
  · simp only [scD, List.map_append]
  refine tw_bindG (tw_treeEnd te.2.2 te.2.1 l4.1 t.2 _ _ _ _ rfl rfl rfl rfl) fun tb => twP_pure ?_ hl4
  simp only [l1AD, tailRD, pkD, scD, aeD, List.map_append]

/-- The decoding of `layer2A`'s value: `c3`, `y9`, `K2`, `ρ_2`, `σ_D`, `z6`, `s4'`. -/
def l2AD (r : LClaim × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    KClaim E2 × List E2 × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, r.2.1.map FE2.toE2, FE2.toE2 r.2.2.1, FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1,
    r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

/-- Fast `layer2A`: layer 2 with the carry waiting, then the wiring and the tree's layers C and D riding. -/
def fLayer2A (h : ℕ) (c : LClaim) (K1 σC : FE2) (z5 : List FE2) :
    VF (LClaim × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 2 c.point c.W.rc + ρ2 * K1)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fTreeEnd (ρ2 * σC) z5 l5.1 l5.2) fun te =>
  VF.bind (fSumcheckB gC3 te.1 4 (List.replicate 4 none)) fun l4 =>
  VF.bind (rideTail c.W vp.2 (l5.1 ++ l4.1, l4.2)) fun t =>
  VF.pure (t.1, l5.1 ++ l4.1, t.2, ρ2, te.2.2, te.2.1, l4.1)

theorem tw_layer2A (h : ℕ) (c : LClaim) (K1 σC : FE2) (z5 : List FE2) :
    TwinP (fun r => r.2.1.length = 9) l2AD
      (layer2A h c.dec (FE2.toE2 K1) (FE2.toE2 σC) (z5.map FE2.toE2)) (fLayer2A h c K1 σC z5) := by
  unfold layer2A fLayer2A
  simp only [rideTail_eq, fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun ρ2 =>
    tw_bindG (tw_packRoundsNE gC3 c.point _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 5 vp.1) fun l5 hl5 =>
    tw_bindG (tw_treeEnd (ρ2 * σC) z5 l5.1 l5.2 _ _ _ _ ?_ rfl rfl rfl) fun te =>
    twP_bind (tw_sumcheckPlainL gC3 4 4 te.1) fun l4 hl4 => ?_
  · rw [toE2_add', toE2_mul', ← iotaVal h 2 c]
  · rw [toE2_mul']
  have hp : (l5.1 ++ l4.1).length = 9 := by rw [List.length_append, hl5, hl4]
  refine tw_bindG (tw_layerTailR _ _ (fun k hk => ?_) vp.2 (l5.1 ++ l4.1, l4.2) hp _ _ rfl ?_) fun t =>
    twP_pure ?_ hp
  · dsimp only [scD]
    rw [← List.map_append]
    exact wt5_dot c _ hp hk
  · simp only [scD, List.map_append]
  · simp only [l2AD, tailRD, scD, aeD, List.map_append]

/-- The decoding of `spongeEndA`'s value: the input end, `y8`, `w_fin`, `z*`, `ℓ`. -/
def a3D (r : FE2 × List FE2 × List FE2) : E2 × List E2 × List E2 :=
  (FE2.toE2 r.1, r.2.1.map FE2.toE2, r.2.2.map FE2.toE2)

/-- The decoding of what the layers hand on besides the claim: `(x*, γ, y)`, the carry, the wiring multiplier, the
tree's state `(σ_D, z6, s4')` and the accumulator's `(λ, hosts, r)`. -/
def restAD (r : (List FE2 × FE2 × List FE2) × FE2 × FE2 × (FE2 × List FE2 × List FE2) × (FE2 × List FE2 × List FE2)) :
    (List E2 × E2 × List E2) × E2 × E2 × (E2 × List E2 × List E2) × (E2 × List E2 × List E2) :=
  ((r.1.1.map FE2.toE2, FE2.toE2 r.1.2.1, r.1.2.2.map FE2.toE2), FE2.toE2 r.2.1, FE2.toE2 r.2.2.1, a3D r.2.2.2.1,
    a3D r.2.2.2.2)

/-- The decoding of `layers6MultiA`'s value. -/
def lAD (r : LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2 × (FE2 × List FE2 × List FE2) ×
    (FE2 × List FE2 × List FE2)) :
    KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × (E2 × List E2 × List E2) × (E2 × List E2 × List E2) :=
  (r.1.dec, restAD r.2)

/-- Fast `layers6MultiA`. -/
def fLayersMultiA (phiF : List FE2 → FE2) (h : ℕ) (rx ry : List FE2) (c : LClaim) (yA yB : FE2) :
    VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2 × (FE2 × List FE2 × List FE2) ×
      (FE2 × List FE2 × List FE2)) :=
  VF.bind (fLayer0A h rx ry c yA yB) fun r0 =>
  VF.bind (fLayer1A phiF h r0.1 r0.2.1 r0.2.2.1 r0.2.2.2.1 (r0.1.point ++ r0.2.2.2.2)) fun r1 =>
  VF.bind (fLayer2A h r1.1 r1.2.2.1 r1.2.2.2.2.1 r1.2.2.2.2.2.1) fun r2 =>
  VF.pure (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, r2.2.2.2.1 * r1.2.2.2.1,
    (r2.2.2.2.2.1, r2.2.2.2.2.2.1, r2.2.2.2.2.2.2),
    (r0.2.2.2.1, c.point ++ rhoPowFE2 ++ ry ++ r0.1.point, r1.2.2.2.2.2.2))

theorem tw_layers6MultiA (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, FE2.toE2 (phiF p) = phi (p.map FE2.toE2)) (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3)
    (c : LClaim) (yA yB : FE2) :
    TwinP (fun r => r.2.1.2.2.length = 13) lAD
      (layers6MultiA phi h (rx.map FE2.toE2) (ry.map FE2.toE2) c.dec (FE2.toE2 yA) (FE2.toE2 yB))
      (fLayersMultiA phiF h rx ry c yA yB) := by
  unfold layers6MultiA fLayersMultiA
  refine twP_bind (tw_layer0A h rx ry hry c yA yB) fun r0 _ => ?_
  have e : (l0AD r0).1.point ++ (l0AD r0).2.2.2.2 = (r0.1.point ++ r0.2.2.2.2).map FE2.toE2 := by
    simp only [l0AD, LClaim.dec, List.map_append]
  rw [e]
  refine twP_bind (tw_layer1A phi phiF hphi h r0.1 r0.2.1 r0.2.2.1 r0.2.2.2.1 _) fun r1 hr1 =>
    twP_bind (tw_layer2A h r1.1 r1.2.2.1 r1.2.2.2.2.1 r1.2.2.2.2.2.1) fun r2 hr2 => twP_pure ?_ ?_
  · simp only [lAD, restAD, a3D, l0AD, l1AD, l2AD, LClaim.dec, List.map_append, toE2_mul', powMap]
  · show (r1.2.1.2.2 ++ r2.2.1).length = 13
    rw [List.length_append, hr1, hr2]

end Lvm6.KBB.Six.Fast
