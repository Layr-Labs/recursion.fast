import WeightedBoundary
import SixCheckpointFastLayers
import FourCheckpointSuccessor
import SixCheckpointJoin

-- WeightedSix.lean
section
/-!
# The homogeneous rider rounds on the shape-B sponge layers
The equality-weighted zerocheck and product-tree riders of the four-checkpoint layers send quadratic rounds in the
homogeneous form of `WeightedFamily` (from soispoke's `91c692a6-0699-40bf-9d5f-538f6ec86fed`, which applied it to the
six-checkpoint layers). This module collects
* the families and starting values of the two warped riders (`zRound_family`, `treeRound_family`, `treeRound_nil`,
  `zRound_start`) and the error unit of a quadratic round of group `gC3` (`errG_q3`);
* the compiled twins: `fWarp` (the homogeneous point in the word field, `fWarp_dec`, with one square root per
  coordinate since `√(1 + z) = 1 + √z`) and the fast tree boundaries `fTreeEndW`, `fTreeLastW`
  (`tw_treeEndWE`, `tw_treeLastWE`).
-/
set_option autoImplicit false
namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal
section Warped
variable {β:Type}
theorem zRound_family (rd:Rider β) (z x:List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.zRound rd z x q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z (fun q u ↦ rd.G q (x ++ u))
theorem treeRound_family (leaf:β→ℕ→E2) (d:ℕ) (z:List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.treeRound leaf d z q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z
    (fun q p ↦ Tree.mle (leaf q) (d+1) (p ++ [0]) * Tree.mle (leaf q) (d+1) (p ++ [1]))
theorem treeRound_nil (leaf:β→ℕ→E2) {d:ℕ} (hd:d < 7) {z:List E2} (hz:z.length=d) (q:β) :
    WeightedFamily.treeRound leaf d z q []=Tree.mle (leaf q) d z:=by
  subst hz
  exact WeightedFamily.tree_start leaf WeightedFamily.third WeightedFamily.third_ne_zero
    WeightedFamily.third_ne_one z hd q
theorem zRound_start (rd:Rider β) (p z x:List E2) (hp:p.length=16) (hz:z.length=5)
    (hx:x.length=16) (q:β) :
    rd.zEq (p ++ z) q x=WeightedFamily.zRound rd z x q [] :=
  WeightedFamily.zero_start rd WeightedFamily.third WeightedFamily.third_ne_zero WeightedFamily.third_ne_one
    p z x hp hz hx q
theorem errG_q3:((1:ℕ):ℝ≥0∞) * errG gC3 2 + 0≤εS:=errG_c2
end Warped
end Lvm6.KBB.Six
namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Finset
theorem sqrtE2_one_add (x:E2):WeightedFamily.sqrtE2 (1 + x)=1 + WeightedFamily.sqrtE2 x:=by
  unfold WeightedFamily.sqrtE2
  rw [add_pow_char_pow,one_pow]
def fRootPair (z:FE2):FE2 × FE2 :=
  let s:=WeightedFamily.sqrtFE2 z
  (1 + s,s)
theorem fRootPair_dec (z:FE2) :
    (FE2.toE2 (fRootPair z).1,FE2.toE2 (fRootPair z).2)=WeightedFamily.rootPair (FE2.toE2 z):=by
  simp only [fRootPair,WeightedFamily.rootPair,toE2_add',toE2_one',WeightedFamily.toE2_sqrtFE2,
    sqrtE2_one_add]
def fWarp (z s:List FE2):Option (FE2 × List FE2):=WeightedFamily.coordinates (z.map fRootPair) s
def warpD (r:FE2 × List FE2):E2 × List E2:=(FE2.toE2 r.1,r.2.map FE2.toE2)
theorem coordinates_map : ∀ (ps:List (FE2 × FE2)) (ts:List FE2),
    WeightedFamily.coordinates (ps.map fun r ↦ (FE2.toE2 r.1,FE2.toE2 r.2)) (ts.map FE2.toE2) =
      (WeightedFamily.coordinates ps ts).map warpD
  | [],[] => by simp [WeightedFamily.coordinates,warpD]
  | [],_ :: _ => by simp [WeightedFamily.coordinates]
  | _ :: _,[] => by simp [WeightedFamily.coordinates]
  | (a,b) :: ps,t :: ts => by
    have ih:=coordinates_map ps ts
    have hd:FE2.toE2 a + (FE2.toE2 b - FE2.toE2 a) * FE2.toE2 t=FE2.toE2 (a + (b - a) * t):=by
      rw [toE2_add',toE2_mul',FE2.toE2_sub]
    have hz:FE2.toE2 (a + (b - a) * t)=0↔a + (b - a) * t=0 :=
      ⟨fun h ↦ FE2.toE2_injective (h.trans toE2_zero'.symm),fun h ↦ by rw [h,toE2_zero']⟩
    simp only [List.map_cons,WeightedFamily.coordinates,WeightedFamily.scale,hd,hz,ih]
    by_cases h0:a + (b - a) * t=0
    · simp only [h0,if_true,Option.map_none]
    · simp only [h0,if_false]
      cases WeightedFamily.coordinates ps ts with
      | none => rfl
      | some r =>
        simp only [Option.map_some,warpD,List.map_cons,div_eq_mul_inv,← coe_tE]
        rw [map_mul,map_pow,map_mul,map_mul,map_inv₀]
theorem fWarp_dec (z s:List FE2) :
    WeightedFamily.warp (z.map FE2.toE2) (s.map FE2.toE2)=(fWarp z s).map warpD:=by
  have hz:(z.map FE2.toE2).map WeightedFamily.rootPair =
      (z.map fRootPair).map fun r ↦ (FE2.toE2 r.1,FE2.toE2 r.2):=by
    simp only [List.map_map,Function.comp_def,fRootPair_dec]
  unfold WeightedFamily.warp fWarp
  rw [hz,coordinates_map]
theorem twW_failR {α γ:Type} {R:ByteArray→γ→α→Prop} :
    Twin R (VerifierProgram.fail:VerifierProgram α) (fun _ _ => none):=by
  intro π tr
  rw [replayP_fail]
  exact Option.Rel.none
def fTreeEndW (m:FE2) (z s:List FE2) (V:FE2):VF (FE2 × List FE2 × FE2) :=
  match fWarp z s with
  | none => fun _ _ => none
  | some (scale,u) =>
    VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' => VF.bind (fE2Sample gC1) fun σ =>
    VF.pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
      u ++ [ρ'],σ)
theorem tw_treeEndW (m:FE2) (z s:List FE2) (V:FE2) :
    TwinF aeD (WeightedFamily.treeEndW (FE2.toE2 m) (z.map FE2.toE2) (s.map FE2.toE2) (FE2.toE2 V))
      (fTreeEndW m z s V):=by
  unfold WeightedFamily.treeEndW fTreeEndW
  rw [fWarp_dec]
  cases fWarp z s with
  | none => exact twW_failR
  | some r =>
    obtain ⟨scale,u⟩:=r
    simp only [Option.map_some,warpD]
    exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' => tw_bind (tw_e2Sample gC1) fun σ =>
      tw_pure (by simp only [aeD,toE2_add',toE2_mul',toE2_getD,toE2_one',List.map_append,List.map_cons,
        List.map_nil])
def fTreeLastW (m:FE2) (z s:List FE2) (V:FE2):VF (FE2 × List FE2 × FE2) :=
  match fWarp z s with
  | none => fun _ _ => none
  | some (scale,u) =>
    VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' =>
    VF.pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)),u ++ [ρ'],(1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)
theorem tw_treeLastW (m:FE2) (z s:List FE2) (V:FE2) :
    TwinF aeD (WeightedFamily.treeLastW (FE2.toE2 m) (z.map FE2.toE2) (s.map FE2.toE2) (FE2.toE2 V))
      (fTreeLastW m z s V):=by
  unfold WeightedFamily.treeLastW fTreeLastW
  rw [fWarp_dec]
  cases fWarp z s with
  | none => exact twW_failR
  | some r =>
    obtain ⟨scale,u⟩:=r
    simp only [Option.map_some,warpD]
    exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' =>
      tw_pure (by simp only [aeD,toE2_add',toE2_mul',toE2_getD,toE2_one',List.map_append,List.map_cons,
        List.map_nil])
theorem tw_treeEndWE (m:FE2) (z s:List FE2) (V:FE2) (mE:E2) (zE sE:List E2) (VE:E2)
    (hm:mE=FE2.toE2 m) (hz:zE=z.map FE2.toE2) (hs:sE=s.map FE2.toE2) (hV:VE=FE2.toE2 V) :
    TwinF aeD (WeightedFamily.treeEndW mE zE sE VE) (fTreeEndW m z s V):=by
  subst hm hz hs hV
  exact tw_treeEndW m z s V
theorem tw_treeLastWE (m:FE2) (z s:List FE2) (V:FE2) (mE:E2) (zE sE:List E2) (VE:E2)
    (hm:mE=FE2.toE2 m) (hz:zE=z.map FE2.toE2) (hs:sE=s.map FE2.toE2) (hV:VE=FE2.toE2 V) :
    TwinF aeD (WeightedFamily.treeLastW mE zE sE VE) (fTreeLastW m z s V):=by
  subst hm hz hs hV
  exact tw_treeLastW m z s V
theorem fRootPair_zero_dec:WeightedFamily.rootPair (0:E2)=(1,0):=by
  simp [WeightedFamily.rootPair,WeightedFamily.sqrtE2_one,WeightedFamily.sqrtE2_zero]
theorem coordinates_singular :
    WeightedFamily.coordinates [((1:E2),(0:E2))] [(1:E2)]=none:=by
  simp [WeightedFamily.coordinates,WeightedFamily.scale]
end Lvm6.KBB.Six.Fast
end

-- FourCheckpointSecondRider.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.KBB.Six Finset
open Lvm.ASM (εS)
open scoped ENNReal
structure PositionExit where
  point:List E2
  positions:List E2
  tail:PivotOut
def PositionExit.Holds {n:ℕ} (e:PositionExit) (a b:List E2→Fin n→ℕ→E2):Prop :=
  e.tail.value=(∑ i,values e.tail.sent i * aMle (b e.point i) 0 e.positions) +
    ∑ i,aMle (a e.point i) 0 e.positions * e.tail.beta^(i.val+1)
private theorem exit_equiv {n:ℕ} (e:PositionExit) (a b:List E2→Fin n→ℕ→E2) (r:E2) :
    PivotHolds e.tail (fun i ↦ aMle (a e.point i) 0 e.positions)
      (fun i ↦ aMle (b e.point i) 0 e.positions) r ↔
      e.tail.carry=r ∧ e.Holds a b := Iff.rfl
variable {β:Type} [Finite β] {C:List Ev→Set β} {T:ℝ≥0∞}
def secondLayer (phi:List E2→E2) (point:List E2) (initial:E2) (K0 m0 lam:E2) (pt25:List E2) :
    VerifierProgram (PositionExit × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2) :=
  VerifierProgram.require (ne01 point) >>= fun _ ↦
  e2Samples gC1 5 >>= fun τ' ↦ e2Sample gC1 >>= fun μ ↦ e2Sample gC1 >>= fun ρ1 ↦
  packRoundsN gC3 point (initial + ρ1 * K0) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 2 none) >>= fun l2 ↦
  accEnd phi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 >>= fun ae ↦
  sumcheckE2 gC3 ae.1 3 (List.replicate 3 none) >>= fun l3 ↦
  match WeightedFamily.warp τ' (l2.1 ++ l3.1) with
  | none => VerifierProgram.fail
  | some (zs,x5) =>
    e2Reads 3 >>= fun abc ↦ e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρw ↦
    WeightedFamily.treeEndW ae.2.2 ae.2.1 l3.1 (l3.2 +
        μ * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
        ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) >>= fun te ↦
    sumcheckE2 gC3 te.1 3 (List.replicate 4 none) >>= fun l4 ↦
    pivot true 4 l4.2 >>= fun t ↦
    WeightedFamily.treeEndW te.2.2 te.2.1 l4.1 t.carry >>= fun tb ↦
    pure (⟨vp.2,l2.1 ++ l3.1 ++ l4.1,t⟩,(vp.2 ++ x5,γ,l4.1),tb.1,ρw,tb.2.2,tb.2.1,pt25 ++ vp.2 ++ l2.1)
open Classical in
noncomputable def secondLayerSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (rd:Rider β) (ar:AccRider β) (pt:List E2) (hp:pt.length=16)
    (initial:E2) (hostA:β→List E2→E2)
    (as bs:β→List E2→Fin 4→ℕ→E2)
    (eqFamily:EqFamilyF hostA pt 2)
    (bridge : ∀ q p,p.length=16→hostA q p=positionFamily (as q p) (bs q p) [])
    (oldHosts point25:List E2) (hh25:oldHosts.length=25) (hp25:point25.length=25)
    (carry accMul:E2) (ht:((1:ℕ):ℝ≥0∞) * errG gC1 1 + T≤εS) :
    Spec (secondLayer ar.phi pt initial carry accMul ar.lam point25)
      (Doomed C (fun q ↦ initial=hostA q [] ∧
        ZeroOnF (rd.δ q) pt 21∧carry=accMul * ar.P q (oldHosts.map some) point25∧R q))
      (fun out hist ↦ ne01 pt∧out.1.point.length=16∧out.1.positions.length=9 ∧
        out.1.tail.sent.length=4∧out.2.1.1.length=21 ∧
        out.2.1.2.2.length=4∧out.2.2.2.2.2.1.length=5∧out.2.2.2.2.2.2.length=43 ∧
        Doomed C (fun q ↦ out.1.Holds (as q) (bs q)∧out.2.2.1 =
          out.2.2.2.1 * rd.wPl out.2.1.2.1 out.2.1.1 q out.2.1.2.2 + out.2.2.2.2.1 *
            Tree.mle (ar.leaf q ((oldHosts ++ pt).map some ++ [none,none])
              out.2.2.2.2.2.2) 5 out.2.2.2.2.2.1∧R q) hist) εS 0 T:=by
  let Old:=fun q ↦ carry=accMul * ar.P q (oldHosts.map some) point25
  unfold secondLayer
  refine (Spec.require (T:=0) (Post:=fun _ hist ↦ ne01 pt ∧
      Doomed C (fun q ↦ initial=hostA q [] ∧
        ZeroOnF (rd.δ q) pt 21∧Old q∧R q) hist) fun _ hd hn ↦ ⟨hn,hd⟩).bind' fun _ ↦ ?_
  by_cases hn:ne01 pt
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((zeroMoreSpec (T:=0) hst hcard (g:=gC1) (by norm_num) rd.δ
      (fun q ↦ initial=hostA q []∧Old q∧R q) pt (n:=21) (m:=4)
      (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz,hc,hk,hr⟩ ↦ ⟨hc,hz,hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tau ↦ ?_
  by_cases htau:tau.length=5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ htau hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h21:(pt ++ tau).length=21:=by simp [hp,htau]
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num) (initial) 0
      (fun q ↦ hostA q []) (fun q ↦ rd.zEq (pt ++ tau) q [])
      (fun q ↦ Old q∧R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc,hz,hk,hr⟩ ↦
      ⟨(rd.zEq_nil_iff _ h21 q).1 hz.symm,hc,hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mu ↦ ?_
  let hostZ:=fun q pre ↦ hostA q pre + mu * rd.zEq (pt ++ tau) q pre
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num) (initial) carry
      (fun q ↦ hostZ q []) (fun q ↦ accMul * ar.P q (oldHosts.map some) point25) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc,hk,hr⟩ ↦ ⟨JoinsTo.of_zero hc,hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  let m:=join * accMul
  let ms41:=(oldHosts ++ pt).map some
  let ms43:=ms41 ++ [none,none]
  have hm41:ms41.length=41:=by simp [ms41,hp,hh25]
  have hm43:ms43.length=43:=by simp [ms43,hm41]
  have eqHost:=((EqFamilyF.mono eqFamily (by norm_num:2≤3)).addMul
      (rd.zEq_eqFamily_take pt tau h21) (by norm_num) mu).addMul
      (ar.toMixRider.eqFamily (oldHosts.map some) point25 pt (by simp [hh25,hp25])
        (by rw [hp,hp25]; norm_num) hn) (by norm_num) m
  refine ((packGNSpec (T:=0) hst hcard R eqHost (by norm_num) (g:=gC3) (by norm_num)
      errG_c3 pt [] (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr⟩ ↦ ⟨JoinsTo.of_eq (by
      simpa only [m,ar.toMixRider.eq_nil,mul_assoc] using hv),hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp:vp.2.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt41:=point25 ++ vp.2
  have hpt41:pt41.length=41:=by simp [pt41,hp25,hvp]
  let host:=fun q pre ↦ positionFamily (as q vp.2) (bs q vp.2) pre
  let hostZero:=fun q pre ↦ host q pre + mu * WeightedFamily.zRound rd tau vp.2 q pre
  have zF:PlainFamilyF (fun q acc ↦ WeightedFamily.zRound rd tau vp.2 q acc) 2 5:=by
    have:=zRound_family rd tau vp.2
    rwa [htau] at this
  have hostZeroF:=((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).le (by norm_num:5≤9)).addMul
    zF le_rfl le_rfl mu
  have pairF:=(hostZeroF.le (by norm_num:2≤5)).addMul
    (ar.toMixRider.plainFamily ms41 pt41 2 (hm41.trans hpt41.symm) (by rw [hpt41]))
    (by norm_num) le_rfl m
  refine ((sumcheckGSpec (T:=0) hst hcard R pairF (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      rw [hv,List.nil_append,bridge q vp.2 hvp,
        zRound_start rd pt tau vp.2 hp htau hvp q,ar.toMixRider.pl_nil,
        ar.toMixRider.eq_full _ _ _ q (hvp.trans hp.symm)]
      simp [ms41,pt41],hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun two ↦ ?_
  by_cases h2:two.1.length=2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h2 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt43:=pt41 ++ two.1
  have hpt43:pt43.length=43:=by simp [pt43,hpt41,h2]
  let leaf:=fun q ↦ ar.leaf q ms43 pt43
  refine ((accEndSpecA (T:=0) hst hcard ar rfl rfl m ms43 pt43 hm43 hpt43 two.2
      (fun q ↦ hostZero q two.1) R εS_lt_one (grp_le (by unfold grpEps epsS; norm_num)) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simpa only [List.nil_append,h2,List.replicate_succ,List.replicate_zero] using hv,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun ae ↦ ?_
  by_cases hz3:ae.2.1.length=3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have threeF:=(hostZeroF.shift two.1).addMul (treeRound_family leaf 3 ae.2.1)
    le_rfl (by omega) ae.2.2
  refine ((sumcheckGSpec (T:=0) hst hcard R threeF (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 3 [] ae.1 (by simp [h2])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simpa only [List.append_nil,treeRound_nil leaf (by norm_num) hz3] using hv,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun three ↦ ?_
  by_cases h3:three.1.length=3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let five:=two.1 ++ three.1
  have h5:five.length=5:=by simp [five,h2,h3]
  cases hwarp:WeightedFamily.warp tau five with
  | none => exact Spec.fail
  | some val =>
  obtain ⟨zs,x5⟩:=val
  have hx5:x5.length=5:=(WeightedFamily.warp_lengths hwarp).2.trans htau
  let xs:=vp.2 ++ x5
  have hxs:xs.length=21:=by simp [xs,hvp,hx5]
  let tr:=fun q ↦ ae.2.2 * WeightedFamily.treeRound leaf 3 ae.2.1 q three.1
  refine ((e2ReadsSpec (T:=0) hst (fun q ↦ three.2=hostZero q five + tr q∧R q) zero_le 2).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc:abc.length=3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let removed:=three.2 + mu * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0))
  refine ((batch3Spec (T:=0) hst hcard (g:=gC2) (by norm_num) abc habc
      (fun q ↦ rd.vals q xs) (fun q ↦ rd.vlen q _) (fun q ↦ removed=host q five + tr q∧R q)
      errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,heq,hr⟩ ↦ ⟨by
      dsimp only [hostZero]
      rw [WeightedFamily.zRound_full rd tau vp.2 five x5 zs q hvp htau hwarp,← hv]
      unfold removed at heq
      rw [split_add heq.symm]
      unfold Ty.zfinE
      ring,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun gamma ↦ ?_
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num) removed
      (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
      (fun q ↦ host q five + tr q) (fun q ↦ rd.wPl gamma xs q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc,hwire,hr⟩ ↦ ⟨by rw [← rd.wPl_nil gamma _ hxs q]; exact hwire,hc,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wireMul ↦ ?_
  let combined:=removed + wireMul * (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
  let rest:=fun q ↦ host q five + wireMul * rd.wPl gamma xs q []
  refine ((WeightedFamily.treeEndWSpec (T:=0) hst hcard ae.2.2 ae.2.1 three.1 combined leaf 3 h3 rest R
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr⟩ ↦ ⟨JoinsTo.of_eq (by
      change combined=_; rw [hv]; ring),hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun te ↦ ?_
  by_cases hz4:te.2.1.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have fourF:=(((((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2))).shift five).le (N':=4) (by omega)).addMul
    (rd.wPl_plainFamily gamma xs) (by norm_num) (by norm_num) wireMul).addMul
    (treeRound_family leaf 4 te.2.1) le_rfl (by omega) te.2.2
  refine ((sumcheckGSpec (T:=0) hst hcard R fourF (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 4 [] te.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simpa only [List.append_nil,treeRound_nil leaf (by norm_num) hz4] using hv,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun four ↦ ?_
  by_cases h4:four.1.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all:=five ++ four.1
  have h9:all.length=9:=by simp [all,h5,h4]
  let wire:=fun q ↦ wireMul * rd.wPl gamma xs q four.1
  let carried:=fun q ↦ wire q + te.2.2 * WeightedFamily.treeRound leaf 4 te.2.1 q four.1
  let aa:=fun q (i:Fin 4) ↦ aMle (as q vp.2 i) 0 all
  let bb:=fun q (i:Fin 4) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotSpec (T:=0) hst hcard R true 3 aa bb carried four.2
    (pivot_budget (by decide:4≤6))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [position_full _ _ h9,add_assoc]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
  by_cases hsent:tail.sent.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hsent hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((WeightedFamily.treeEndWSpec (T:=T) hst hcard te.2.2 te.2.1 four.1 tail.carry leaf 4 h4 wire
    (fun q ↦ (PositionExit.mk vp.2 all tail).Holds (as q) (bs q)∧R q) ht).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q h ↦
      ⟨(exit_equiv ⟨vp.2,all,tail⟩ (as q) (bs q) (carried q)).mpr ⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tb ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hn,hvp,h9,hsent,by simpa [xs] using hxs,h4,hd.1,hpt43,
    Doomed.mono hd.2 fun q ⟨hk,hc,hr⟩ ↦ ⟨hc,hk,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
end

-- FourCheckpointThirdRider.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal
variable {β:Type} [Finite β] {C:List Ev→Set β} {T:ℝ≥0∞}
def thirdLayer (pt:List E2) (initial:E2) (K1 σC:E2) (z5:List E2) :
    VerifierProgram (PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 pt (initial + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 5 none) >>= fun l5 ↦
  WeightedFamily.treeEndW (ρ2 * σC) z5 l5.1 l5.2 >>= fun te ↦
  sumcheckE2 gC3 te.1 3 (List.replicate 4 none) >>= fun l4 ↦
  pivot true 6 l4.2 >>= fun t ↦
  pure (⟨vp.2,l5.1 ++ l4.1,t⟩,l5.1 ++ l4.1,t.carry,ρ2,te.2.2,te.2.1,l4.1)
open Classical in
noncomputable def thirdLayerSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (pt:List E2) (hpt:pt.length=16) (initial:E2) (hostA:β→List E2→E2)
    (as bs:β→List E2→Fin 6→ℕ→E2)
    (eqFamily:EqFamilyF hostA pt 2)
    (bridge : ∀ q p,p.length=16→hostA q p=positionFamily (as q p) (bs q p) [])
    (rd:Rider β) (γ:E2) (xs wirePre:List E2) (hw:wirePre.length=4)
    (leaf:β→ℕ→E2) (z:List E2) (hz:z.length=5)
    (carry wireMul treeMul:E2) (hb:((1:ℕ):ℝ≥0∞) * errG 3 6 + T≤εS) :
    Spec (thirdLayer pt initial carry treeMul z)
      (Doomed C (fun q ↦ initial=hostA q [] ∧
        carry=wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z∧R q))
      (fun out hist ↦ out.1.point.length=16∧out.1.tail.sent.length=6∧out.1.positions=out.2.1∧out.2.1.length=9 ∧
        out.2.2.2.2.2.1.length=6∧out.2.2.2.2.2.2.length=4 ∧
        Doomed C (fun q ↦ out.1.Holds (as q) (bs q) ∧
          out.2.2.1=out.2.2.2.1 * wireMul * rd.wPl γ xs q (wirePre ++ out.2.1) +
            out.2.2.2.2.1 * WeightedFamily.treeRound leaf 6 out.2.2.2.2.2.1 q out.2.2.2.2.2.2∧R q) hist) εS 0 T:=by
  let pending:=fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z
  unfold thirdLayer
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc,hk,hr⟩ ↦
      ⟨hc,hk,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T:=0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num:2≤3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr⟩ ↦ ⟨hv,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp:vp.2.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hostWire:=(position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  have five:=(hostWire.le (by norm_num:5≤9)).addMul (treeRound_family leaf 5 z)
    (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T:=0) hst hcard R five (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      rw [hv,List.nil_append,bridge q vp.2 hp,treeRound_nil leaf (by norm_num) hz]
      simp only [pending,List.append_nil,mul_add,mul_assoc,add_assoc],hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf:first.1.length=5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let rest:=fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((WeightedFamily.treeEndWSpec (T:=0) hst hcard (join * treeMul) z first.1 first.2
    leaf 5 hf rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun split ↦ ?_
  by_cases hz6:split.2.1.length=6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz6 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have four:=(hostWire.shift first.1).addMul (treeRound_family leaf 6 split.2.1)
    (by norm_num) (by omega) split.2.2
  refine ((sumcheckGSpec (T:=0) hst hcard R four (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 4 [] split.1 (by simp [hf])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simpa only [List.append_nil,treeRound_nil leaf (by norm_num) hz6] using hv,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hl:last.1.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all:=first.1 ++ last.1
  have h9:all.length=9:=by simp [all,hf,hl]
  let carried:=fun q ↦ join * wireMul * rd.wPl γ xs q (wirePre ++ all) +
    split.2.2 * WeightedFamily.treeRound leaf 6 split.2.1 q last.1
  let aa:=fun q (i:Fin 6) ↦ aMle (as q vp.2 i) 0 all
  let bb:=fun q (i:Fin 6) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotSpec (T:=T) hst hcard R true 5 aa bb carried last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [position_full _ _ h9,add_assoc]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp,hd.1,rfl,h9,hz6,hl,
    Doomed.mono hd.2 fun q h ↦
      ⟨(exit_equiv ⟨vp.2,all,t⟩ (as q) (bs q) (carried q)).mpr ⟨h.2.1,h.1⟩,h.2.2⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
end
