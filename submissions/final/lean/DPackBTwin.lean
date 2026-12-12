import DPackBOpen
import Lvm6VTwBW
import Subfield32TwinVTwBW

namespace Lvm6.Subfield32.Fast.PackB
open Lvm6.V
open Lvm6.Subfield32.Fast

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

def yF : FE2 := ⟨0,1⟩
def conjF (x : FE2) : FE2 := ⟨x.re + FK.x*x.im, x.im⟩

theorem toE2_y : FE2.toE2 yF = Lvm6.Subfield32.Deployed.PackB.Y := rfl
theorem conjF_ok (x : FE2) : FE2.toE2 (conjF x) = Lvm6.Subfield32.Deployed.PackB.conjE (FE2.toE2 x) := by
  apply QuadraticAlgebra.ext
  · change FK.toBF64 (x.re+FK.x*x.im) = _
    simp only [FK.toBF64_add,FK.toBF64_mul]
    rfl
  · change FK.toBF64 x.im = -FK.toBF64 x.im
    exact eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)

def uF (f : List FE2 → FE2) (x : List FE2) : FE2 :=
  (yF-conjF yF)⁻¹ * (f (0::x) - conjF yF * f (1::x))
def vF (f : List FE2 → FE2) (x : List FE2) : FE2 := f (1::x) - uF f x
def weightF (f : List FE2 → FE2) (ρ : FE2) (x : List FE2) : FE2 :=
  uF f x + ρ*conjF (vF f (x.map conjF))

theorem weight_ok (f : List FE2 → FE2) (Φ : List E2 → E2)
    (hf : ∀ x, Φ (x.map FE2.toE2) = FE2.toE2 (f x)) (ρ : FE2) (x : List FE2) :
    Lvm6.Subfield32.Deployed.PackB.packedWeight Φ (FE2.toE2 ρ) (x.map FE2.toE2) = FE2.toE2 (weightF f ρ x) := by
  have hmap : (x.map FE2.toE2).map Lvm6.Subfield32.Deployed.PackB.conjE = (x.map conjF).map FE2.toE2 := by
    simp only [List.map_map]; exact List.map_congr_left (fun a _ ↦ (conjF_ok a).symm)
  have hf' (x : List FE2) : Lvm6.Subfield32.Deployed.PackB.U Φ (x.map FE2.toE2) = FE2.toE2 (uF f x) := by
    unfold Lvm6.Subfield32.Deployed.PackB.U uF Lvm6.Subfield32.Deployed.PackB.δ
    rw [show 0 :: x.map FE2.toE2 = ((0:FE2)::x).map FE2.toE2 by simp,
      show 1 :: x.map FE2.toE2 = ((1:FE2)::x).map FE2.toE2 by simp,hf,hf]
    simp [conjF_ok,toE2_y]
  unfold Lvm6.Subfield32.Deployed.PackB.packedWeight weightF Lvm6.Subfield32.Deployed.PackB.V vF
  rw [hmap,hf',hf',show 1 :: (x.map conjF).map FE2.toE2 = ((1:FE2)::x.map conjF).map FE2.toE2 by simp,hf]
  simp [conjF_ok]

/-- Each branch is affine in the lane selector.  Evaluating at this normalized
    point contracts both endpoint evaluations into one call to the claim. -/
def uScale : FE2 := (yF-conjF yF)⁻¹ * (1-conjF yF)
def uPoint : FE2 := (-conjF yF) * (1-conjF yF)⁻¹
def vScale : FE2 := (yF-conjF yF)⁻¹ * (yF-1)
def vPoint : FE2 := yF * (yF-1)⁻¹

def affineWeightF (f : List FE2 → FE2) (ρ : FE2) (x : List FE2) : FE2 :=
  uScale * f (uPoint::x) + ρ * conjF (vScale * f (vPoint::x.map conjF))

theorem affineWeight_ok {n : ℕ} (f : List FE2 → FE2) (Φ : List E2 → E2)
    (hf : ∀ x, Φ (x.map FE2.toE2) = FE2.toE2 (f x)) (hma : Whir.MA (n+1) Φ)
    (ρ : FE2) (x : List FE2) :
    Lvm6.Subfield32.Deployed.PackB.packedWeight Φ (FE2.toE2 ρ) (x.map FE2.toE2) = FE2.toE2 (affineWeightF f ρ x) := by
  let Y := Lvm6.Subfield32.Deployed.PackB.Y
  let cY := Lvm6.Subfield32.Deployed.PackB.conjE Y
  have d : Y - cY ≠ 0 := Lvm6.Subfield32.Deployed.PackB.delta_ne
  have hU : 1 - cY ≠ 0 := by
    intro h
    have him := congrArg QuadraticAlgebra.im (sub_eq_zero.mp h)
    change (0 : K) = -1 at him
    simp at him
  have hV : Y - 1 ≠ 0 := by
    intro h
    have him := congrArg QuadraticAlgebra.im (sub_eq_zero.mp h)
    change (1 : K) = 0 at him
    exact one_ne_zero him
  have u (z : List FE2) :
      Lvm6.Subfield32.Deployed.PackB.U Φ (z.map FE2.toE2) = FE2.toE2 (uScale * f (uPoint::z)) := by
    unfold Lvm6.Subfield32.Deployed.PackB.U Lvm6.Subfield32.Deployed.PackB.δ
    rw [toE2_mul', ← hf]
    simp only [List.map_cons, uPoint, uScale, toE2_mul', FE2.toE2_inv,
      FE2.toE2_sub, FE2.toE2_neg, conjF_ok,toE2_y,FE2.toE2_one]
    change (Y-cY)⁻¹ * (_-cY*_) = (Y-cY)⁻¹*(1-cY) * Φ ((-cY*(1-cY)⁻¹)::z.map FE2.toE2)
    rw [hma.1 (-cY*(1-cY)⁻¹)]
    field_simp [d,hU]
    <;> ring
  have v (z : List FE2) :
      Lvm6.Subfield32.Deployed.PackB.V Φ (z.map FE2.toE2) = FE2.toE2 (vScale * f (vPoint::z)) := by
    unfold Lvm6.Subfield32.Deployed.PackB.V Lvm6.Subfield32.Deployed.PackB.U Lvm6.Subfield32.Deployed.PackB.δ
    rw [toE2_mul', ← hf]
    simp only [List.map_cons, vPoint, vScale, toE2_mul', FE2.toE2_inv,
      FE2.toE2_sub, conjF_ok,toE2_y,FE2.toE2_one]
    change Φ (1::z.map FE2.toE2) - (Y-cY)⁻¹ * (_-cY*_) = (Y-cY)⁻¹*(Y-1) * Φ ((Y*(Y-1)⁻¹)::z.map FE2.toE2)
    rw [hma.1 (Y*(Y-1)⁻¹)]
    field_simp [d,hV]
    <;> ring
  have hmap : (x.map FE2.toE2).map Lvm6.Subfield32.Deployed.PackB.conjE = (x.map conjF).map FE2.toE2 := by
    simp only [List.map_map]; exact List.map_congr_left (fun a _ ↦ (conjF_ok a).symm)
  unfold Lvm6.Subfield32.Deployed.PackB.packedWeight affineWeightF
  rw [hmap, u, v]
  simp [conjF_ok]

def markerF : RndF := ⟨0,0,0,0,yF,0⟩
theorem marker_dec : markerF.dec = Lvm6.Subfield32.Deployed.PackB.marker := by
  simp [markerF,RndF.dec,Lvm6.Subfield32.Deployed.PackB.marker,toE2_y]

def restF := Lvm6.Subfield32.Fast.fMidW 21 64 1 12 4 22 21 4 24 5 22 false (Lvm6.Subfield32.Fast.fFinBW 11 20 2 5 21 6 17 2 8)

def shortF (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 5) fun rs =>
  VF.bind (fTailQry 6 22 32 0 19 16 24 6 (posListF 23 5 35) (Lvm6.Subfield32.Fast.valsMidF true 17 6 23 5 35 (markerF::rs))) fun o =>
  restF (Lvm6.Subfield32.Fast.glueF 16 35 (fun y => φ (alphasF 5 rs ++ y)) o.zv (o.qv.getD 7 0) (posNF 23 5 o.qv))
    (gluedCF (foldsCF 5 rs σ) o.y (o.qv.getD 7 0) 35 o.c)

private theorem glue_claim {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (j : ℕ) (rs : List RndF)
    (σ : FE2) (o : TailOutF) :
    Whir.gluedC (Whir.foldsC j (rs.map RndF.dec) (FE2.toE2 σ)) (o.dec L).y (o.dec L).lam (o.dec L).c =
    FE2.toE2 (gluedCF (foldsCF j rs σ) o.y (o.qv.getD (L.kq+1) 0) L.t o.c) := by
  change Whir.gluedC _ (FE2.toE2 o.y) ((o.qv.map FE2.toE2).getD (L.kq+1) 0)
    (fun k : Fin L.t ↦ FE2.toE2 (o.c.getD k 0)) = _
  rw [foldsC_eq,←toE2_getD]
  exact gluedC_eq _ _ _ _ _
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
theorem short_twin (w : Lvm6.Subfield32.Deployed.WtE.Wt (0+5)) (φ : List FE2 → FE2) (σ : FE2) (hw : Lvm6.Subfield32.Fast.WR 17 5 w φ) :
    TwinF id (Whir.ladPB Lvm6.Subfield32.Deployed.WtE Whir.chalE2Q Lvm6.Subfield32.Deployed.PackB.shortLad w (FE2.toE2 σ))
      (shortF φ σ) := by
  unfold shortF Lvm6.Subfield32.Deployed.PackB.shortLad
  dsimp only [Whir.ladPB]
  have hps : ∀ qv, (List.ofFn fun k ↦ ((Whir.qPos Lvm6.Subfield32.Deployed.PackB.mid.L (qv.map FE2.toE2) k : ℕ))) =
      posListF 23 5 35 qv := fun qv ↦ congrArg List.ofFn (funext fun k ↦
      posE2_val 23 5 7 35 (by decide) (by decide) qv k)
  refine tw_bind (tw_roundsQ 10 5) fun rs ↦ tw_bind (tw_tailQry _ 22 32 0 19 24 _ (posListF 23 5 35) hps
    (Lvm6.Subfield32.Fast.valsMidF true 17 6 23 5 35 (markerF::rs)) fun π hi qv r k ↦ ?_) fun o ↦ ?_
  · rw [Lvm6.Subfield32.Fast.valsMidF,getD_ofFn (t:=35) _ k k.isLt]
    have h := Lvm6.Subfield32.Fast.valsE_eq true 23 6 17 (by decide) (by decide) (by decide) (markerF::rs) hi _ (r.dec π) k
      (posNF 23 5 qv k) (posE2_val 23 5 7 35 (by decide) (by decide) qv k) _ (fun s ↦ Lvm6.Subfield32.Fast.laneVal_eq true π r k s)
    simp only [List.map_cons,marker_dec] at h
    exact h
  · refine Lvm6.Subfield32.Fast.ladPB_claim ?_ (Lvm6.Subfield32.Fast.tw_LB1 _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E (by decide : 0+4+13=16+1) w hw.1 _ _,fun x ↦ ?_⟩)
    · exact glue_claim Lvm6.Subfield32.Deployed.PackB.mid.L 5 rs σ o
    · exact Lvm6.Subfield32.Fast.wGlueE_eq 13 4 16 35 23 (by decide) _ (fun y ↦ φ (alphasF 5 rs ++ y))
        (fun x ↦ Lvm6.Subfield32.Fast.wFolds_val 5 rs w φ (MA_le 5 17 w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD 7 0) (toE2_getD _ _).symm (posNF 23 5 o.qv)
        (fun k ↦ posE2_val 23 5 7 35 (by decide) (by decide) o.qv k) x

def program (f : List FE2 → FE2) (c : FE2) : VF Bool :=
  VF.bind (fRound 10) fun r ↦ shortF (affineWeightF (fun y ↦ f ((padFB y).drop 6 ++ (padFB y).take 6)) r.α)
    (c - conjF r.u₀ + r.α*r.u₀)

theorem program_twin (f : List FE2 → FE2) (c : FE2)
    (hma : Whir.MA 23 (Lvm6.Subfield32.Deployed.w₀B (clDec f c)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.PackB.program (clDec f c)) (program f c) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.w₀B (clDec f c)).2 (x.map FE2.toE2) =
      FE2.toE2 (f ((padFB x).drop 6 ++ (padFB x).take 6)) := fun x ↦ by
    show FE2.toE2 (f (((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6).map FE2.ofE2)) = _
    rw [Lvm6.Subfield32.Fast.padDB_map]
    simp only [←List.map_drop,←List.map_take,←List.map_append,List.map_map,Function.comp_def,FE2.ofE2_toE2,List.map_id']
  unfold Lvm6.Subfield32.Deployed.PackB.program program
  refine tw_bind (tw_round 10) fun r ↦ Lvm6.Subfield32.Fast.ladPB_claim ?_ (short_twin _ _ _ ⟨⟨rfl,Lvm6.Subfield32.Deployed.PackB.ma_packed hma _⟩, ?_⟩)
  · simp [Lvm6.Subfield32.Deployed.PackB.nextC,clDec,RndF.dec,conjF_ok]
  · exact affineWeight_ok (n:=22) _ _ hval hma r.α

end Lvm6.Subfield32.Fast.PackB
