import T24Core

set_option autoImplicit false
set_option maxRecDepth 4000

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK

variable {c : Ctx} {M : Mem}

def headVals24 (M : Mem) (κ a : ℕ) : HeadV24 :=
  (words M a 4, ev2 M (ld2 (hA1 a + 1)) :: draws M (hA1 a + 10) (κ - 2),
    scal M (hA2 κ a) 8, ev2 M (ld2 (hA3 κ a + 1)), scal M (hA4 κ a) 21,
    ev2 M (ld2 (hA5 κ a + 1)) :: draws M (hA5 κ a + 10) 4)

theorem runs_treeHead24 (M : Mem) (κ a : ℕ) :
    Runs M (layItems (headItems24 κ) a) (treeHeadProg24 κ) (· = headVals24 M κ a) := by
  rw [show headItems24 κ = [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++
    ([.G 1] ++ ([.E 21] ++ [.G 3, .D 4])))) from rfl]
  simp only [layItems_append, treeHeadProg24]
  refine runs_bind (runs_kReads' M 4 a) fun δ hδ ↦ runs_bind (runs_gPoint M (by norm_num) _ _)
    fun ρ hρ ↦ runs_bind (runs_e2Reads' M 8 _) fun dd hdd ↦ runs_bind (runs_e2Sample' M
      (by norm_num) _) fun u hu ↦ runs_bind (runs_e2Reads' M 21 _) fun o' ho ↦
    runs_bind' (l₂ := []) (List.append_nil _).symm (runs_gPoint M (by norm_num) _ _) fun lp hlp ↦
    runs_pure ?_
  rw [hδ, hρ, hdd, hu, ho, hlp]
  rfl

/-- The exposed head fields and the complete first-claim representation. -/
def HeadRep24 (M : Mem) (hd : HeadC24) (v : HeadV24) : Prop :=
  hd.δ.map (kv M) = v.1 ∧ hd.ρ.map (ev2 M) = v.2.1 ∧ hd.dd.map (ev2 M) = v.2.2.1 ∧
  ev2 M hd.u = v.2.2.2.1 ∧ hd.o.map (ev2 M) = oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1 ∧
  hd.lp.map (ev2 M) = v.2.2.2.2.2.take 2 ++ [0, 0, 0] ∧
  hd.lanes.map (ev2 M) = eqKernelF (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) ∧
  ClaimRep M (claim24 hd) (firstClaim24 v)

/-- Correspondence of rows 1–7 for an arbitrary stream origin. -/
theorem treeHead24_runs (κ a : ℕ) :
    Hs c M (treeHeadG24 κ a) fun o ↦
      Runs M (layItems (headItems24 κ) a) (treeHeadProg24 κ) (HeadRep24 M o) := by
  unfold treeHeadG24
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦
    hs_bind (hs_g2One _) fun u1 hu1 ↦ ?_
  rw [hz, add_zero] at hone
  refine hs_bind (hs_mapB _ (fun m ↦ u1.val M * ((ddL κ a).getD m default).val M +
      (ld2 (hA3 κ a + 1)).val M * ((ddL κ a).getD (4 + m) default).val M)
    (fun m ↦ hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
      rw [hr, ht, hz, add_zero]) _) fun ol hol ↦ ?_
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes ↦ hs_bind (hs_g2Dot _ _) fun value hvalue ↦
    hs_bind (hs_g2EqTab hz [one] _) fun mu hmu ↦ hs_pure (runs_mono (runs_treeHead24 M κ a) fun v hv ↦ ?_)
  subst hv
  have hol' : ol.map (ev2 M) = oLow (ev2 M (ld2 (hA3 κ a + 1))) (scal M (hA2 κ a) 8) := by
    have : ol.map (ev2 M) = (ol.map (C2.val M)).map FE2.toE2 := by simp [ev2, List.map_map]
    rw [this, hol]
    simp only [oLow, scal, ddL, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, List.cons_append]
    simp only [ev2, hu1, FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    norm_num
  have hlp : (lpL κ a).map (ev2 M) = (headVals24 M κ a).2.2.2.2.2 := by
    simp [lpL, headVals24, draws, List.map_map]
  -- K1z: the lane cells are the first two drawn coordinates and three copies of the zero cell.
  have hz0 : ev2 M z = 0 := by simp [ev2, hz]
  have hlpz : ((lpL κ a).take 2 ++ [z, z, z]).map (ev2 M) =
      (headVals24 M κ a).2.2.2.2.2.take 2 ++ [0, 0, 0] := by
    rw [List.map_append, List.map_take, hlp]
    simp [hz0]
  have hlan := (eqTab_ev2 hone _ hlanes).trans (congrArg eqKernelF hlpz)
  have ho : ((List.range 21).map fun i ↦ ld2 (hA4 κ a + 2 * i)).map (ev2 M) = scal M (hA4 κ a) 21 := by
    simp [scal, List.map_map]
  refine ⟨?_, ?_, ?_, rfl, ?_, hlpz, hlan, ?_, ?_, ?_, ?_⟩
  · simp [words, kv, lk, List.map_map]; rfl
  · simp [draws, List.map_map]; rfl
  · simp [scal, List.map_map]; rfl
  · rw [List.map_append, hol', ho]; rfl
  · change ev2 M value = (firstClaim24 (headVals24 M κ a)).value
    rw [ev2, hvalue, hz, zero_add, ev2_sum, List.map_map]
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    rw [hm, zip_map_mul, List.map_take, hlan, List.map_append, hol', ho]
    simp only [firstClaim24, firstClaimSF, dotF, foldl_add_eq_sum,
      show Shape.tape.segments - 1 = 0 from rfl,
      show (eqKernelF ([] : List E2)).getD 0 0 = 1 from rfl, one_mul, zero_add]
    rfl
  · change mu.map (ev2 M) = (firstClaim24 (headVals24 M κ a)).mu
    rw [eqTab_ev2 hone _ hmu, List.map_take]
    simp [firstClaim24, firstClaimSF, headVals24, draws, List.map_map]; rfl
  · simp [claim24, firstClaim24, firstClaimSF, headVals24, draws, List.map_map, List.map_drop]; rfl
  · change firstWeightsF (((lpL κ a).take 2 ++ [z, z, z]).map (ev2 M)) = _
    exact congrArg firstWeightsF hlpz

end R9T24
