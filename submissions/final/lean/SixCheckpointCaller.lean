import SixCheckpointSlot

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

section CallerB

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

/-- Middle-state mismatch for segment `m < 5`, lane `l < 25`, instance `x`. -/
def midDeltaB (m l x : ℕ) : E2 :=
  kF (laneWord (roundsFrom (4 * m) 4 (inState h col m x)) l) +
    kF (col (x + 2 ^ h * (25 * (m + 1) + l)))

/-- Zero-test table for `r` in `2 ^ (h + 8)`: `t < 125` middle states (`m = t / 25, l = t % 25`),
`125 ≤ t < 125 + nt` output lanes tied to `Y`. -/
def callDeltaB (w : ℕ) : E2 :=
  let t := w / 2 ^ h
  let x := w % 2 ^ h
  if t < 125 then midDeltaB h col (t / 25) (t % 25) x
  else if t < 125 + nt then
    kF (Y (t - 125) x) + kF (laneWord (roundsFrom 20 4 (inState h col 5 x)) (t - 125))
  else 0

theorem valid_of_callDeltaB_zero (hnt : nt ≤ 25)
    (hz : ZeroOnF (callDeltaB h nt col Y) [] (h + 8)) :
    RegionValidB h col ∧ Lvm.KG.OutRel h nt col Y := by
  rw [zeroOnF_nil] at hz
  have hp := Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h, ∀ t < 256, callDeltaB h nt col Y (x + 2 ^ h * t) = 0 :=
    fun x hx t ht ↦ hz _ (by rw [pow_add]; nlinarith)
  have hmid : ∀ m < 5, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (roundsFrom (4 * m) 4 (inState h col m x)) l = col (x + 2 ^ h * (25 * (m + 1) + l)) := by
    intro m hm x hx l hl
    have := at_ x hx (25 * m + l) (by omega)
    simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
      show 25 * m + l < 125 by omega, ite_true, show (25 * m + l) / 25 = m by omega,
      show (25 * m + l) % 25 = l by omega, midDeltaB] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv : RegionValidB h col := by
    intro m hm x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl, ← hmid m hm x hx l hl, laneWord, Lvm.KG.lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (125 + l) (by omega)
  simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
    show ¬ 125 + l < 125 by omega, ite_false, show 125 + l < 125 + nt by omega, ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this), RegionValidB_out hv hx]

theorem callDeltaB_zeroOn {r v : List E2} (hr : r.length = h) (hnt : nt ≤ 25)
    (hout : ∀ l < 25, stepMleK h r (fun x ↦ laneWord (segStateB (inState h col) 5 4 x) l) = v.getD l 0)
    (hmid : ∀ m < 5, ∀ l < 25,
      stepMleK h r (fun x ↦ laneWord (segStateB (inState h col) m 4 x) l) =
        stepMleK h r (fun x ↦ laneWord (inState h col (m + 1) x) l))
    (htied : ∀ l < nt, stepMleK h r (Y l) = v.getD l 0) :
    ZeroOnF (callDeltaB h nt col Y) r (h + 8) := by
  intro t ht
  rw [hr, show h + 8 - h = 8 by omega] at ht
  unfold foldTF
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDeltaB h nt col Y (w + 2 ^ h * t) =
      if t < 125 then midDeltaB h col (t / 25) (t % 25) w
      else if t < 125 + nt then
        kF (Y (t - 125) w) + kF (laneWord (roundsFrom 20 4 (inState h col 5 w)) (t - 125))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    rw [callDeltaB, Lvm.KG.idx_div h hw', Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm' : t / 25 < 5 := by omega
    have hl' : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have hm : stepMleK h r (fun x ↦ laneWord (roundsFrom (4 * (t / 25)) 4 (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) := by
      have := hmid (t / 25) hm' (t % 25) hl'
      have ef : (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) =
          fun x ↦ laneWord (inState h col (t / 25 + 1) x) (t % 25) :=
        funext fun x ↦ by rw [laneWord_inState h col (t / 25 + 1) x hl']
      rw [ef]
      simpa only [segStateB, segIndexB, ite_eq_left (show t / 25 < 6 by omega)] using this
    simp only [stepMleK] at hm
    simp only [midDeltaB, mul_add, Finset.sum_add_distrib, hm]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 125) (by omega)
    have h4 : stepMleK h r (fun x ↦ laneWord (roundsFrom 20 4 (inState h col 5 x)) (t - 125)) =
        v.getD (t - 125) 0 := by
      exact hout (t - 125) (by omega)
    simp only [stepMleK] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

end CallerB

open Lvm6.Ride

structure EndOut where
  pt : List E2
  rs : List E2
  w : List E2
  v : E2

abbrev CoreOut := (HeadOut × EndOut) × RideOut × AccOut
abbrev SpOut := List E2 × List E2 × (HeadOut × EndOut)

def core (phi : List E2 → E2) (h : ℕ) (r sl : List E2) (yA yB : E2) : VerifierProgram CoreOut :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  e2Read >>= fun c ↦
  layers phi h rx ry (firstClaimB r (sl.take 3) rx ry [] c) yA yB >>= fun out ↦
  pure ((⟨sl, c, out.1, [], c⟩, ⟨out.1.point.take h, out.1.point.drop h, out.1.weights, out.1.value⟩), out.2)

def caller (phi : List E2 → E2) (h : ℕ) (yA yB : E2) : VerifierProgram (SpOut × RideOut × AccOut) :=
  e2Samples gC1 h >>= fun r ↦
  gPoint gSegB 8 >>= fun sl ↦
  core phi h r sl yA yB >>= fun out ↦ pure ((r, sl.drop 3, out.1), out.2)

def physicalClaims (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (r : List E2) (hd : HeadOut) (en : EndOut) : Prop :=
  midSum h col Y r (hd.sl.take 3) ((hd.sl.drop 3).take 3) (hd.sl.drop 6) = hd.cout ∧
  SlotTrue6 h col en.pt en.rs en.w en.v

def coreShape (h : ℕ) (out : CoreOut) : Prop :=
  out.1.1.sl.length = 9 ∧ layerShape h out.1.1.claim out.2.1 out.2.2 ∧
    out.1.2.pt.length = h ∧ out.1.2.rs.length = 3

variable {β : Type} [Finite β] {C : List Ev → Set β}

set_option maxRecDepth 6000 in
open Classical in
noncomputable def coreSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (r sl : List E2)
    (hr : r.length = 13) (hsl : sl.length = 9) (yA yB : E2) :
    Spec (core phi 13 r sl yA yB)
      (Doomed C (fun q ↦ ZeroOnF (startDeltaB 13 (inState 13 (col q)) r
          ((List.range 25).map (fun l ↦ stepMleK 13 r (Y q l)))) sl 9 ∧
        ZeroOnF (rd.δ q) [] 21 ∧ yA = SA q ∧ yB = SB q ∧ R q))
      (fun out hist ↦ coreShape 13 out ∧ Doomed C (fun q ↦ physicalClaims 13 (col q) (Y q) r out.1.1 out.1.2 ∧
        riderClaims rd ar q out.2.1 out.2.2 ∧ R q) hist) εS 0 0 := by
  let rs := sl.take 3
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  have hrs : rs.length = 3 := by simp [rs,hsl]
  have hrx : rx.length = 3 := by simp [rx,hsl]
  have hry : ry.length = 3 := by simp [ry,hsl]
  have hcat : rs ++ rx ++ ry = sl := by
    dsimp [rs,rx,ry]; rw [List.append_assoc, show (6 : ℕ) = 3 + 3 from rfl, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  unfold core
  refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun c ↦ ?_
  refine ((layersSpec (T := 0) hst hcard (fun q ↦ c = midSum 13 (col q) (Y q) r rs rx ry ∧ R q)
      rd ar phi SA SB hlam hphi hstart (fun q ↦ inState 13 (col q)) 13 rfl rx ry hry
      (firstClaimB r rs rx ry [] c) (firstClaimB_shape (rx := rx) (ry := ry) (output := []) c hr hrs) (by simp only [firstClaimB]) yA yB errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hz, ha, hb, hop, hr'⟩ ↦ ⟨by
      rw [← hcat]
      exact zeroOn_of_firstB 13 (inState 13 (col q)) hr hrs hrx hry c
        ((openTrue_physical 13 (col q) (Y q) r rs rx ry c).mpr hop) hc, hz, ha, hb, hr'⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun out ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨⟨hsl, hd.1, by simp [hd.1.1.1], by simp [hd.1.1.1]⟩,
    Doomed.mono hd.2 fun q ⟨⟨hm, he⟩, hride, hr'⟩ ↦ ⟨by
      unfold ClaimTrueB; unfold SlotTrue6 at he; rw [← slotSum_eq _ _ _ hd.1.1]; exact he.symm,
      hride,hm.symm,hr'⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

open Classical in
noncomputable def callerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (nt : ℕ) (hnt : nt ≤ 25) (yA yB : E2) :
    Spec (caller phi 13 yA yB)
      (Doomed C (fun q ↦ RegionValidB 13 (col q) ∧ Lvm.KG.OutRel 13 nt (col q) (Y q) ∧
        ZeroOnF (rd.δ q) [] 21 ∧ yA = SA q ∧ yB = SB q ∧ R q))
      (fun out hist ↦ out.1.1.length = 13 ∧ out.1.2.1.length = 6 ∧ coreShape 13 (out.1.2.2, out.2) ∧
        Doomed C (fun q ↦ physicalClaims 13 (col q) (Y q) out.1.1 out.1.2.2.1 out.1.2.2.2 ∧
          riderClaims rd ar q out.2.1 out.2.2 ∧ R q) hist) εS 0 0 := by
  let Side := fun q ↦ ZeroOnF (rd.δ q) [] 21 ∧ yA = SA q ∧ yB = SB q ∧ R q
  unfold caller
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB 13 nt (col q) (Y q)) Side (n := 13 + 8) (m := 12) (by norm_num) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hr⟩ ↦
      ⟨(valid_of_callDeltaB_zero 13 nt (col q) (Y q) hnt hz).1,
       (valid_of_callDeltaB_zero 13 nt (col q) (Y q) hnt hz).2, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
  by_cases hr : r.length = 13
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let ys := fun q ↦ (List.range 25).map (fun l ↦ stepMleK 13 r (Y q l))
  let delta := fun q ↦ startDeltaB 13 (inState 13 (col q)) r (ys q)
  refine ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 8 (ZeroAliveF delta Side 9) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) delta Side 9 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hr'⟩ ↦ by
      obtain ⟨hm, ho⟩ := claims_of_zeroOnB 13 (inState 13 (col q)) r (ys q) hz
      refine ⟨callDeltaB_zeroOn _ nt _ _ hr hnt ho hm (fun l hl ↦ ?_), hr'⟩
      have hl' : l < 25 := lt_of_lt_of_le hl hnt
      change stepMleK 13 r (Y q l) = (ys q).getD l 0
      rw [List.getD_eq_getElem _ _ (by simp [ys,hl'])]
      simp [ys])
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun sl ↦ ?_
  by_cases hsl : sl.length = 9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((coreSpec hst hcard R rd ar phi SA SB hlam hphi hstart col Y r sl hr hsl yA yB).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hr'⟩ ↦ ⟨hsl.le,hz,hr'⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun out ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hr,by simp [hsl],hd.1,hd.2⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six
