/-
  Wave 1A 1-rider-per-round Stage 2H Ride + FROB6 doom-calculus soundness (`Lvm6.RideH1`).

  Proves `rideBodyH1_doom`: `DoomSpec` for `rideBodyH1`, transferring doom of
  `TreeOkAt 17 q h ∧ SGood6At contRows q ∧ Ty.TGood6 inst q` to doom of
  `fcl.Holds 22 q ∧ ∀ c ∈ st, c.Holds 22 q` at `εI` (lead `0`, no commitment).
-/
import Lvm6RideH1Prog
import Lvm6KLayerSpecH
import Lvm6KTreeSpec
import Lvm6KMultiSponge
import Lvm6TySpecP
import Lvm6SpPhase
import Lvm6VGuardAt

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.RideH1

open RecursionFast LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState laneWord laneWord_inState)
open Lvm.E2V Lvm.E2T Lvm6 Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.H Lvm6.FrobK Lvm6.QC.Frob6 Lvm6.AsmFrob6 Lvm6.QK.En.Frob6
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Error bounds, head-matching read specs, and no-commit helpers -/

private theorem errG_tau_S : ((1 : ℕ) : ℝ≥0∞) * errG Ty.gTau 1 + 0 ≤ εS := by
  rw [εS_eq_εI]; exact Ty.errsE_at.factsE.1

private theorem errG_gamma_S : ((1 : ℕ) : ℝ≥0∞) * errG Ty.gGamma 2 + 0 ≤ εS := by
  rw [εS_eq_εI]; exact Ty.errsE_at.factsE.2.2.1

private theorem errG_kappa_S : errG Ty.gKappa 1 ≤ εS := by
  rw [εS_eq_εI]; exact Ty.errsE_at.factsE.2.2.2.2.1

private theorem errG_t_S : errG Ty.gT Ty.phiVarsE ≤ εS := by
  rw [εS_eq_εI]; exact Ty.errsE_at.factsE.2.2.2.2.2

/-- Head-matching `e2ReadsSpec` avoiding `whnf` unfolding of `e2Reads (n + 1)` vs `e2Reads k`. -/
private noncomputable def e2ReadsSpecN {β : Type} {C : List Ev → Set β}
    (hst : Stable C) (A : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    (n : ℕ) → 0 < n → Spec (e2Reads n) (Doomed C A) (fun v h ↦ v.length = n ∧ Doomed C A h) εS 0 T
  | 0, hn => absurd hn (by omega)
  | m + 1, _ => e2ReadsSpec hst A hT m

/-- Head-matching `kReadsSpec` avoiding `whnf` unfolding. -/
private noncomputable def kReadsSpecN {β : Type} {C : List Ev → Set β}
    (hst : Stable C) (A : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    (n : ℕ) → 0 < n → Spec (kReads n) (Doomed C A) (fun v h ↦ v.length = n ∧ Doomed C A h) εS 0 T
  | 0, hn => absurd hn (by omega)
  | m + 1, _ => kReadsSpec hst A hT m

private theorem follows_e2Reads : ∀ n, Follows (e2Reads n) (List.replicate n .rd)
  | 0 => rfl
  | n + 1 => by
    have h1 : List.replicate (n + 1) Op.rd = [Op.rd] ++ (List.replicate n .rd ++ []) := by
      simp [List.replicate_succ]
    rw [h1]
    exact Follows.bind' follows_e2Read fun _ ↦
      Follows.bind' (follows_e2Reads n) fun _ ↦ rfl

private theorem follows_e2Samples (g : ℕ) : ∀ n,
    Follows (e2Samples g n) (List.replicate n [Op.rd, .smp]).flatten
  | 0 => rfl
  | n + 1 => by
    have h1 : (List.replicate (n + 1) [Op.rd, .smp]).flatten =
        [Op.rd, .smp] ++ ((List.replicate n [Op.rd, .smp]).flatten ++ []) := by
      simp [List.replicate_succ]
    rw [h1]
    exact Follows.bind' (follows_e2Sample g) fun _ ↦
      Follows.bind' (follows_e2Samples g n) fun _ ↦ rfl

private theorem nc_accProgE (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay)
    (yIn : E2) (a rxy vs : List E2) : (Ty.accProgE Q lay yIn a rxy vs).NoCommit := by
  let os : List Op := (List.replicate Ty.selBitsE [Op.rd, .smp]).flatten ++
    (List.replicate (Ty.phiVarsE + 1) .rd ++ ([.rd, .smp] ++ []))
  have hf : Follows (Ty.accProgE Q lay yIn a rxy vs) os := by
    unfold Ty.accProgE
    exact Follows.bind' (follows_e2Samples Ty.gKappa Ty.selBitsE) fun _ ↦
      Follows.bind' (follows_e2Reads (Ty.phiVarsE + 1)) fun _ ↦
        Follows.bind' (follows_e2Sample Ty.gT) fun _ ↦
          follows_require _
  refine hf.noCommit fun ht w hm ↦ ?_
  have hall : os.all (fun o ↦ match o with | .cap _ _ => false | _ => true) = true := by
    decide +kernel
  have := (List.all_eq_true.mp hall) (.cap ht w) hm
  simp at this

/-! ## The 8 rider plain families (`Fr*`) -/

section RiderFamilies

variable {β : Type}

/-- Rider `.spOut` (`len = 8, deg = 2`): sponge middle-state opening family. -/
def frSpOut (stk : β → Stack) (st : RSt1) (q : β) (acc : List E2) : E2 :=
  FmFB 12 (SP.spOf (stk q)) st.spR (st.spSl.take 3) (st.spSl.drop 3) acc

theorem frSpOut_plain (stk : β → Stack) (st : RSt1) :
    PlainFamilyF (frSpOut stk st) 2 8 :=
  FmFB_plain 12 (fun q ↦ SP.spOf (stk q)) st.spR (st.spSl.take 3) (st.spSl.drop 3)

theorem frSpOut_nil (stk : β → Stack) (st : RSt1) (q : β)
    (hv : st.spCst = frSpOut stk st q []) :
    OpenTrueB 12 (inState 12 (SP.spOf (stk q))) st.spR (st.spSl.take 3) (st.spSl.drop 3) st.spCst := by
  have hsum : ∀ m ∈ range 7, ∑ l ∈ range 25, eqAtF (st.spSl.drop 3) l *
      stepMleK 12 st.spR (fun x ↦ SP.spOf (stk q) (x + 2 ^ 12 * (25 * (m + 1) + l))) =
      ∑ l ∈ range 25, eqAtF (st.spSl.drop 3) l *
      stepMleK 12 st.spR (fun x ↦ laneWord (inState 12 (SP.spOf (stk q)) (m + 1) x) l) :=
    fun m _ ↦ Finset.sum_congr rfl fun l hl' ↦ by
      rw [show (fun x ↦ SP.spOf (stk q) (x + 2 ^ 12 * (25 * (m + 1) + l))) =
        (fun x ↦ laneWord (inState 12 (SP.spOf (stk q)) (m + 1) x) l) from
          funext fun x ↦ (laneWord_inState 12 (SP.spOf (stk q)) (m + 1) x (Finset.mem_range.1 hl')).symm]
  rw [OpenTrueB, hv, frSpOut, FmFB_nil]
  exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm)

theorem frSpOut_full (stk : β → Stack) (st : RSt1) (q : β) (pt : List E2) (cout : E2)
    (hr : st.spR.length = 12) (hpt : pt.length = 8)
    (hcol : stepMleK 20 (st.spR ++ pt) (SP.spOf (stk q)) = cout) :
    midWtB (st.spSl.take 3) (st.spSl.drop 3) pt * cout = frSpOut stk st q pt := by
  rw [frSpOut, FmFB, cubeSumF_full _ hpt, WmFB_eq, QmFB_full _ hr hpt, hcol]

/-- Riders `.spL0, .spL1, .spL2` (`len = 26, deg = 3`): 15 eq-mode row rounds + 11 plain position rounds. -/
noncomputable def frSpL (Tq : β → States) (cl : KClaim E2) (q : β) (acc : List E2) : E2 :=
  if acc.length ≤ 15 then
    eqPre cl.point acc * FPB (Tq q) 12 cl.weights cl.point acc
  else
    eqPre cl.point (acc.take 15) * FXB (Tq q) 12 cl.weights (acc.take 15) 1 (acc.drop 15)

theorem frSpL_plain (Tq : β → States) (cl : KClaim E2) (hs : ClaimShapeB 12 cl) :
    PlainFamilyF (frSpL Tq cl) 3 26 := by
  have hpt : cl.point.length = 15 := hs.1
  have hEq := eq_toPlain (FPB_eqFamily (h := 12) (w := cl.weights) Tq cl.point hpt)
  intro q acc hacc
  by_cases h15 : acc.length < 15
  · have hEq' := hEq q acc (by omega)
    have ha : frSpL Tq cl q acc = eqPlain cl.point (fun q a ↦ FPB (Tq q) 12 cl.weights cl.point a) q acc := by
      simp only [frSpL, eqPlain, Nat.le_of_lt h15, ↓reduceIte]
    have has : ∀ x, frSpL Tq cl q (acc ++ [x]) =
        eqPlain cl.point (fun q a ↦ FPB (Tq q) 12 cl.weights cl.point a) q (acc ++ [x]) := fun x ↦ by
      have hle : (acc ++ [x]).length ≤ 15 := by simp; omega
      simp only [frSpL, eqPlain, hle, ↓reduceIte]
    refine ⟨hEq'.1.congr (fun x ↦ (has x).symm), ?_⟩
    rw [ha, has 0, has 1]; exact hEq'.2
  · by_cases heq : acc.length = 15
    · have hFx := FXB_plainFamily (h := 12) (w := cl.weights) Tq acc 1 q [] (by norm_num)
      have ha : frSpL Tq cl q acc = eqPre cl.point acc * FXB (Tq q) 12 cl.weights acc 1 [] := by
        simp only [frSpL, show acc.length ≤ 15 by omega, ↓reduceIte]
        rw [FPB_full _ _ _ _ _ hpt heq, FXB_nil, one_mul]
      have has : ∀ x, frSpL Tq cl q (acc ++ [x]) =
          eqPre cl.point acc * FXB (Tq q) 12 cl.weights acc 1 [x] := fun x ↦ by
        have hgt : ¬ (acc ++ [x]).length ≤ 15 := by simp; omega
        simp only [frSpL, hgt, ↓reduceIte]
        have ht : (acc ++ [x]).take 15 = acc := by rw [← heq, List.take_left]
        have hd : (acc ++ [x]).drop 15 = [x] := by rw [← heq, List.drop_left]
        rw [ht, hd]
      refine ⟨(hFx.1.const_mul (eqPre cl.point acc)).congr (fun x ↦ (has x).symm), ?_⟩
      rw [ha, has 0, has 1, ← mul_add]; exact congrArg (HMul.hMul _) hFx.2
    · have hgt : 15 < acc.length := by omega
      have hdrop : (acc.drop 15).length < 11 := by simp; omega
      have hFx := FXB_plainFamily (h := 12) (w := cl.weights) Tq (acc.take 15) 1 q (acc.drop 15) hdrop
      have ha : frSpL Tq cl q acc =
          eqPre cl.point (acc.take 15) * FXB (Tq q) 12 cl.weights (acc.take 15) 1 (acc.drop 15) := by
        simp only [frSpL, show ¬ acc.length ≤ 15 by omega, ↓reduceIte]
      have has : ∀ x, frSpL Tq cl q (acc ++ [x]) =
          eqPre cl.point (acc.take 15) *
            FXB (Tq q) 12 cl.weights (acc.take 15) 1 (acc.drop 15 ++ [x]) := fun x ↦ by
        have hgt' : ¬ (acc ++ [x]).length ≤ 15 := by simp; omega
        simp only [frSpL, hgt', ↓reduceIte]
        have ht : (acc ++ [x]).take 15 = acc.take 15 := List.take_append_of_le_length (by omega)
        have hd : (acc ++ [x]).drop 15 = acc.drop 15 ++ [x] := List.drop_append_of_le_length (by omega)
        rw [ht, hd]
      refine ⟨(hFx.1.const_mul (eqPre cl.point (acc.take 15))).congr (fun x ↦ (has x).symm), ?_⟩
      rw [ha, has 0, has 1, ← mul_add]; exact congrArg (HMul.hMul _) hFx.2

theorem frSpL_nil (Tq : β → States) (step : ℕ) (cl : KClaim E2) (hs : ClaimShapeB 12 cl) (q : β)
    (hv : cl.value + iotaSB 12 step cl = frSpL Tq cl q []) :
    ClaimTrueB (afterRoundB (Tq q) step) 12 cl := by
  simp only [frSpL, List.length_nil, Nat.zero_le, ↓reduceIte, eqPre_nil_right, one_mul] at hv
  exact claimTrueB_of_iota (Tq q) step 12 cl hs.1 hv

theorem frSpL_full (Tq : β → States) (cl : KClaim E2) (hs : ClaimShapeB 12 cl) (q : β)
    (pt t : List E2) (hpt : pt.length = 26)
    (ht : t.getD 0 0 = TkB (Tq q) 12 (pt.take 15) 0 (pt.drop 15) ∧
          t.getD 1 0 = TkB (Tq q) 12 (pt.take 15) 1 (pt.drop 15) ∧
          t.getD 2 0 = TkB (Tq q) 12 (pt.take 15) 2 (pt.drop 15)) :
    eqPre cl.point (pt.take 15) *
      dotF ((eqKernelF (pt.drop 15)).take keccakBits) cl.weights *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = frSpL Tq cl q pt := by
  have hgt : ¬ pt.length ≤ 15 := by omega
  have hpos : (pt.drop 15).length = 11 := by simp [hpt]
  simp only [frSpL, hgt, ↓reduceIte]
  rw [FXB_full _ _ _ _ _ _ hpos, mul_assoc (eqPre cl.point (pt.take 15))]
  exact congrArg (eqPre cl.point (pt.take 15) * ·)
    (final_checkBN (Tq q) 12 cl.weights (pt.take 15) (pt.drop 15) _ t hpos hs.2 ht rfl)

/-- Rider `.spEnd` (`len = 8, deg = 2`): unpacked sponge input end (`FROB6`, no `E 64`). -/
def frSpEnd (stk : β → Stack) (cl : KClaim E2) (q : β) (acc : List E2) : E2 :=
  FsFB 12 (SP.spOf (stk q)) cl acc

theorem frSpEnd_plain (stk : β → Stack) (cl : KClaim E2) :
    PlainFamilyF (frSpEnd stk cl) 2 8 :=
  FsFB_plain 12 (fun q ↦ SP.spOf (stk q)) cl

theorem frSpEnd_nil (stk : β → Stack) (cl : KClaim E2) (hs : ClaimShapeB 12 cl) (q : β)
    (hv : cl.value = frSpEnd stk cl q []) :
    ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 3) 12 cl := by
  rw [ClaimTrueB, ← FsFB_nil 12 (SP.spOf (stk q)) cl hs]; exact hv

theorem frSpEnd_full (stk : β → Stack) (cl : KClaim E2) (hs : ClaimShapeB 12 cl) (q : β)
    (pt : List E2) (vSp : E2) (hpt : pt.length = 8)
    (hb : BitClaim.Holds 22
      ⟨cl.point.take 12 ++ pt ++ bitsF 2 2,
       (List.range 64).map fun z ↦ spWtB (cl.point.drop 12) cl.weights pt z, vSp⟩ (stk q)) :
    vSp = frSpEnd stk cl q pt := by
  have ha : (cl.point.take 12).length = 12 := by simp [hs.1]
  have hlen20 : (cl.point.take 12 ++ pt).length = 20 := by rw [List.length_append, ha, hpt]
  have hlen22 : (cl.point.take 12 ++ pt ++ bitsF 2 2 : List E2).length = 22 := by
    rw [List.length_append, hlen20, bitsF_length]
  unfold BitClaim.Holds at hb
  dsimp only at hb
  rw [frSpEnd, FsFB, cubeSumF_full _ hpt, ← hb]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hom : ((List.range 64).map fun z ↦ spWtB (cl.point.drop 12) cl.weights pt z).getD z 0 =
      spWtB (cl.point.drop 12) cl.weights pt z := by
    simp [List.getD_eq_getElem?_getD, hz']
  rw [hom, spWtB_eq 12 cl pt hz', ← slices_eqFB 12 (SP.spOf (stk q)) ha hpt z]
  refine congrArg (HMul.hMul _) ?_
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt (cl.point.take 12 ++ pt ++ bitsF 2 2) (boolPt 22 x) *
    bitE (stk q x) z)]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [SP.eqPtN hlen22]]
  refine (SP.sum_block hlen20 (by norm_num : 2 < 2 ^ 2) (fun n ↦ bitE (stk q n) z)).trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (2 : ℕ) ^ 20 * 2 = 2 ^ 21 by norm_num, K.bitE_eq]
  rfl

/-- Rider `.link` (`len = 12, deg = 2`): sponge continuation link. -/
def frLink (contRows : List ℕ) (st : RSt1) (stk : β → Stack) (q : β) (acc : List E2) : E2 :=
  FksF 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x) (SP.mOf (stk q))
    (SP.xOf (stk q)) (st.kchal.drop 12) (st.kchal.take 12) acc

theorem frLink_plain (contRows : List ℕ) (st : RSt1) (stk : β → Stack) :
    PlainFamilyF (frLink contRows st stk) 2 12 :=
  FksF_plain 12 10 contRows (st.kchal.drop 12) (fun q ↦ SP.spOf (stk q))
    (fun q x l ↦ SP.yOf (stk q) l x) (fun q ↦ SP.mOf (stk q)) (fun q ↦ SP.xOf (stk q))
    (st.kchal.take 12)

theorem frLink_nil (contRows : List ℕ) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (st : RSt1) (hkc : st.kchal.length = 17) (stk : β → Stack) (q : β)
    (hv : 0 = frLink contRows st stk q []) :
    ZeroOnF (ksDeltaF 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
      (SP.mOf (stk q)) (SP.xOf (stk q))) st.kchal 17 :=
  ks_zero_of_claimF 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
    (SP.mOf (stk q)) (SP.xOf (stk q)) (fun h0 ↦ by have := hrows 0 h0; omega)
    (fun i hi ↦ (hrows i hi).2) hkc hv

theorem frLink_full (contRows : List ℕ) (hnd : contRows.Nodup)
    (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (st : RSt1) (hkc : st.kchal.length = 17) (stk : β → Stack) (q : β)
    (pt vals : List E2) (hpt : pt.length = 12)
    (hK : KsClaimsE2 12 10 (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
      (SP.mOf (stk q)) (SP.xOf (stk q)) (st.kchal.drop 12) pt vals) :
    contShiftF contRows (st.kchal.take 12) pt * vals.getD 0 0 +
      eqEvalF (st.kchal.take 12) pt *
        (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0) =
      frLink contRows st stk q pt := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  rw [frLink, FksF_end 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
    (SP.mOf (stk q)) (SP.xOf (stk q)) (st.kchal.drop 12) (by norm_num) hnd hrows
    (by simp [hkc]) hpt, h1, h2, h3, h4]

/-- Rider `.zc` (`len = 20, deg = 3`): plain form of typed zerocheck (`eqPlain τ`). -/
def frZc (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (stk : β → Stack) (q : β) (acc : List E2) : E2 :=
  eqPlain st.τ (fun q a ↦ eqCubeSumF st.τ Lvm.Typed.xVars
    (Ty.zeroGE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) a) q acc

theorem frZc_plain (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (hτ : st.τ.length = 20)
    (stk : β → Stack) : PlainFamilyF (frZc Ti pw st stk) 3 20 := by
  have h := eq_toPlain (eqCubeSumF_eqFamily st.τ Lvm.Typed.xVars 2 hτ
    (fun q ↦ Ty.zeroGE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))))
    fun q pre post ↦ Ty.polyLEF_zeroGE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) pre post)
  rwa [hτ] at h

theorem frZc_nil (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (hτ : st.τ.length = 20)
    (stk : β → Stack) (q : β) (hv : 0 = frZc Ti pw st stk q []) :
    ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) st.τ 20 := by
  intro v hv'
  rw [hτ, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv'
  rw [hv', ← Ty.zeroGE_cube Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) hτ]
  rw [frZc, eqPlain_nil] at hv
  exact hv.symm

theorem frZc_full (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (hτ : st.τ.length = 20)
    (stk : β → Stack) (q : β) (pt v : List E2) (hpt : pt.length = 20)
    (hv : v = Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) pt) :
    eqPre st.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0) = frZc Ti pw st stk q pt := by
  rw [frZc, eqPlain_full, eqCubeSumF_full _ _ _ hpt hτ, hv]; rfl

/-- Rider `.wire` (`len = 21, deg = 2`): typed wiring sumcheck. -/
def frWire (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (stk : β → Stack) (q : β) (acc : List E2) : E2 :=
  tCubeSumF Lvm.Typed.yVars (Ty.wireGE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) st.γ st.rx) acc

theorem frWire_plain (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (st : RSt1) (stk : β → Stack) :
    PlainFamilyF (frWire Ti pw st stk) 2 21 :=
  tCubeSumF_plainFamily Lvm.Typed.yVars 2 _ fun q pre post ↦
    Ty.polyLEF_wireGE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) st.γ st.rx pre post

theorem frWire_nil (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (st : RSt1)
    (hrx : st.rx.length = 20) (stk : β → Stack) (q : β)
    (hv : Ty.wBatchE st.γ st.abc = frWire Ti pw st stk q []) :
    Ty.wBatchE st.γ st.abc =
      Ty.wBatchE st.γ (Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) st.rx) := by
  rw [hv, frWire, Ty.wire_nil_genE Ti.Q Ti.lay hTi.1 _ st.γ hrx Lvm.Typed.yVars rfl]

theorem frWire_full (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (st : RSt1)
    (stk : β → Stack) (q : β) (pt vs rv : List E2) (hpt : pt.length = 21) (hrv : rv.length = 4)
    (hV : Ty.VsTrueE Ti (st.rx ++ pt) vs)
    (hR : Ty.RegsE Ti Ty.L6 pw pt rv (Ty.toPair (stk q))) :
    Ty.wGE st.γ vs * (sumF rv + Ty.virtE Ti pw pt) = frWire Ti pw st stk q pt := by
  obtain ⟨h0, h1, h2, h3⟩ := hR
  rw [frWire, tCubeSumF_full _ _ hpt, Ty.wireGE, Ty.wireME_vs Ti.Q Ti.lay st.γ st.rx pt vs hV,
    Ty.mleZ_zOfE Ti Ty.L6 pw hTi (Ty.toPair (stk q)).1 (Ty.toPair (stk q)).2 hpt,
    Ty.sumF_fourE rv hrv, h0, h1, h2, h3]

end RiderFamilies

/-! ## Rider progress automaton & static verification of the Wave 1A schedule -/

structure RProg where
  spOut : ℕ := 0
  spL0 : ℕ := 0
  spL1 : ℕ := 0
  spL2 : ℕ := 0
  spEnd : ℕ := 0
  link : ℕ := 0
  zc : ℕ := 0
  wire : ℕ := 0
  deriving DecidableEq, Repr

namespace RProg

def get (p : RProg) : Rider1 → ℕ
  | .spOut => p.spOut
  | .spL0 => p.spL0
  | .spL1 => p.spL1
  | .spL2 => p.spL2
  | .spEnd => p.spEnd
  | .link => p.link
  | .zc => p.zc
  | .wire => p.wire

def set (p : RProg) (r : Rider1) (v : ℕ) : RProg :=
  match r with
  | .spOut => { p with spOut := v }
  | .spL0 => { p with spL0 := v }
  | .spL1 => { p with spL1 := v }
  | .spL2 => { p with spL2 := v }
  | .spEnd => { p with spEnd := v }
  | .link => { p with link := v }
  | .zc => { p with zc := v }
  | .wire => { p with wire := v }

/-- Transitive readiness + untouched successor check for rider `r` at progress `p`. -/
def ready (p : RProg) : Rider1 → Bool
  | .spOut => true
  | .spL0 => p.spOut == 8 && p.spL1 == 0 && p.spL2 == 0 && p.spEnd == 0
  | .spL1 => p.spL0 == 26 && p.spL2 == 0 && p.spEnd == 0
  | .spL2 => p.spL0 == 26 && p.spL1 == 26 && p.spEnd == 0
  | .spEnd => p.spL0 == 26 && p.spL1 == 26 && p.spL2 == 26
  | .link => true
  | .zc => p.wire == 0
  | .wire => p.zc == 20

def step (p : RProg) : Seg → Option RProg
  | .plain _ => some p
  | .ride r k₀ m false =>
      if p.ready r && p.get r == k₀ && decide (0 < m) && decide (k₀ + m < r.len) then
        some (p.set r (k₀ + m))
      else none
  | .ride r k₀ m true =>
      if p.ready r && p.get r == k₀ && decide (0 < m) && k₀ + m == r.len then
        some (p.set r r.len)
      else none

def steps (p : RProg) : List Seg → Option RProg
  | [] => some p
  | s :: ss => (p.step s).bind fun p' ↦ p'.steps ss

def afterLayer (p : RProg) (L : ℕ) : Option RProg :=
  if L = 0 then p.steps l0Plan
  else (p.steps (zPlan L)).bind fun p' ↦ p'.steps (sPlan L)

def afterLayers (p : RProg) : List ℕ → Option RProg
  | [] => some p
  | L :: Ls => (p.afterLayer L).bind fun p' ↦ p'.afterLayers Ls

def init : RProg := {}
def final : RProg := ⟨8, 26, 26, 26, 8, 12, 20, 21⟩

def segsDegOK (dh : ℕ) (ss : List Seg) : Bool :=
  ss.all fun
    | .plain _ => true
    | .ride r _ _ _ => decide (r.deg ≤ dh)

theorem w1a_prog_ok : init.afterLayers (List.range 24) = some final := by decide +kernel

theorem w1a_l0_deg : segsDegOK 3 l0Plan = true ∧ (l0Plan.map Seg.rounds).sum = 8 := by decide +kernel

theorem w1a_layers_deg :
    ∀ L ∈ List.range' 1 23,
      segsDegOK 3 (zPlan L) = true ∧ (zPlan L |>.map Seg.rounds).sum = 6 ∧
      segsDegOK 2 (sPlan L) = true ∧ (sPlan L |>.map Seg.rounds).sum = 3 := by
  have h : (List.range' 1 23).all (fun L ↦
      segsDegOK 3 (zPlan L) && ((zPlan L |>.map Seg.rounds).sum == 6) &&
      segsDegOK 2 (sPlan L) && ((sPlan L |>.map Seg.rounds).sum == 3)) = true := by decide +kernel
  intro L hL
  have h1 := List.all_eq_true.mp h L hL
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

end RProg

/-! ## Deterministic `StShape` and `q`-dependent `RInv` invariants -/

/-- Deterministic shape invariants on `RSt1` at progress `p` (including preserved `spR, spV`). -/
structure StShape (spR0 spV0 : List E2) (p : RProg) (st : RSt1) : Prop where
  hτ : st.τ.length = 20
  hspR : st.spR.length = 12
  hspV : st.spV.length = 25
  hspSl : st.spSl.length = 8
  hkc : st.kchal.length = 17
  hspR_eq : st.spR = spR0
  hspV_eq : st.spV = spV0
  hspCl : ClaimShapeB 12 st.spCl
  hHeld : ∀ r : Rider1, 0 < p.get r → p.get r < r.len → (st.heldPt r).length = p.get r
  hspOm : p.spOut = 8 → st.spOmPt.length = 8
  hlkPt : p.link = 12 → st.lkPt.length = 12
  hrx : p.zc = 20 → st.rx.length = 20 ∧ st.abc.length = 3
  hry : p.wire = 21 → st.ry.length = 21 ∧ st.vs.length = 4 ∧ st.rv.length = 4

theorem StShape.startPt_len {spR0 spV0 : List E2} {p : RProg} {st : RSt1} (hs : StShape spR0 spV0 p st)
    {r : Rider1} {k₀ : ℕ} (hk : p.get r = k₀) (hlt : k₀ < r.len) :
    (startPt st r k₀).length = k₀ := by
  unfold startPt
  split_ifs with h0
  · exact (hs.hHeld r (by omega) (by omega)).trans hk
  · simp; omega

private theorem set_get_ne (p : RProg) (r r' : Rider1) (v : ℕ) (hne : r' ≠ r) :
    (p.set r v).get r' = p.get r' := by
  cases r <;> cases r' <;> simp_all [RProg.set, RProg.get]

private theorem set_get_eq (p : RProg) (r : Rider1) (v : ℕ) : (p.set r v).get r = v := by
  cases r <;> rfl

theorem StShape.setHeld_ok {spR0 spV0 : List E2} {p : RProg} {st : RSt1} (hs : StShape spR0 spV0 p st)
    {r : Rider1} {v : E2} {pt : List E2} {k' : ℕ}
    (hpt : pt.length = k') (hlt : k' < r.len) :
    StShape spR0 spV0 (p.set r k') (st.setHeld r v pt) := by
  refine ⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r' h1 h2
    by_cases heq : r' = r
    · subst heq; rw [set_get_eq] at *; simp [RSt1.setHeld, hpt]
    · rw [set_get_ne p r r' k' heq] at h1 h2 ⊢; simp [RSt1.setHeld, heq, hs.hHeld r' h1 h2]
  · intro h; cases r <;> simp only [RProg.set, Rider1.len, RSt1.setHeld] at h hlt ⊢ <;> first | omega | exact hs.hspOm h
  · intro h; cases r <;> simp only [RProg.set, Rider1.len, RSt1.setHeld] at h hlt ⊢ <;> first | omega | exact hs.hlkPt h
  · intro h; cases r <;> simp only [RProg.set, Rider1.len, RSt1.setHeld] at h hlt ⊢ <;> first | omega | exact hs.hrx h
  · intro h; cases r <;> simp only [RProg.set, Rider1.len, RSt1.setHeld] at h hlt ⊢ <;> first | omega | exact hs.hry h

/-- Non-dependent carrier of `AccOkE` for rider `.wire`. -/
def WireAcc (Ti : Ty.TInst6) (acc : List E2 × E2) : Rider1 → Prop
  | .wire => Ty.AccOkE Ti acc
  | _ => True

section Invariant

variable {β : Type} (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
  (stk : β → Stack)

def SpOutInv (k : ℕ) (st : RSt1) (q : β) : Prop :=
  if k = 0 then
    OpenTrueB 12 (inState 12 (SP.spOf (stk q))) st.spR (st.spSl.take 3) (st.spSl.drop 3) st.spCst
  else if k < 8 then
    st.heldVal .spOut = frSpOut stk st q (st.heldPt .spOut)
  else
    stepMleK 20 (st.spR ++ st.spOmPt) (SP.spOf (stk q)) = st.spCout

def SpChainInv (p : RProg) (st : RSt1) (q : β) : Prop :=
  if p.spL0 < 26 then
    if p.spL0 = 0 then ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 0) 12 st.spCl
    else st.heldVal .spL0 = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 1) st.spCl q (st.heldPt .spL0)
  else if p.spL1 < 26 then
    if p.spL1 = 0 then ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 1) 12 st.spCl
    else st.heldVal .spL1 = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 2) st.spCl q (st.heldPt .spL1)
  else if p.spL2 < 26 then
    if p.spL2 = 0 then ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 2) 12 st.spCl
    else st.heldVal .spL2 = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 3) st.spCl q (st.heldPt .spL2)
  else if p.spEnd < 8 then
    if p.spEnd = 0 then ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 3) 12 st.spCl
    else st.heldVal .spEnd = frSpEnd stk st.spCl q (st.heldPt .spEnd)
  else
    st.spFrob.Holds 22 (stk q)

def LinkInv (k : ℕ) (st : RSt1) (q : β) : Prop :=
  if k = 0 then
    ZeroOnF (ksDeltaF 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
      (SP.mOf (stk q)) (SP.xOf (stk q))) st.kchal 17
  else if k < 12 then
    st.heldVal .link = frLink contRows st stk q (st.heldPt .link)
  else
    KsClaimsE2 12 10 (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
      (SP.mOf (stk q)) (SP.xOf (stk q)) (st.kchal.drop 12) st.lkPt st.lkVals

def TypedInv (p : RProg) (st : RSt1) (q : β) : Prop :=
  if p.zc < 20 then
    Ty.AccOkE Ti acc ∧
      if p.zc = 0 then
        ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) st.τ 20
      else
        st.heldVal .zc = frZc Ti pw st stk q (st.heldPt .zc)
  else if p.wire < 21 then
    Ty.AccOkE Ti acc ∧
      if p.wire = 0 then
        Ty.wBatchE st.γ st.abc =
          Ty.wBatchE st.γ (Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) st.rx)
      else
        st.heldVal .wire = frWire Ti pw st stk q (st.heldPt .wire)
  else
    Ty.RegsE Ti Ty.L6 pw st.ry st.rv (Ty.toPair (stk q))

/-- The combined rider invariant at progress `p`. -/
def RInv (p : RProg) (st : RSt1) (q : β) : Prop :=
  SpOutInv stk p.spOut st q ∧ SpChainInv stk p st q ∧
    LinkInv contRows stk p.link st q ∧ TypedInv Ti pw acc stk p st q

/-- Family of rider `r` at state `st`. -/
noncomputable def riderFam (r : Rider1) (st : RSt1) : β → List E2 → E2 :=
  match r with
  | .spOut => frSpOut stk st
  | .spL0 => frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 1) st.spCl
  | .spL1 => frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 2) st.spCl
  | .spL2 => frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 3) st.spCl
  | .spEnd => frSpEnd stk st.spCl
  | .link => frLink contRows st stk
  | .zc => frZc Ti pw st stk
  | .wire => frWire Ti pw st stk

theorem riderFam_plain {spR0 spV0 : List E2} {p : RProg} {st : RSt1} (hs : StShape spR0 spV0 p st)
    (r : Rider1) : PlainFamilyF (riderFam Ti pw contRows stk r st) r.deg r.len := by
  cases r with
  | spOut => exact frSpOut_plain stk st
  | spL0 => exact frSpL_plain _ st.spCl hs.hspCl
  | spL1 => exact frSpL_plain _ st.spCl hs.hspCl
  | spL2 => exact frSpL_plain _ st.spCl hs.hspCl
  | spEnd => exact frSpEnd_plain stk st.spCl
  | link => exact frLink_plain contRows st stk
  | zc => exact frZc_plain Ti pw st hs.hτ stk
  | wire => exact frWire_plain Ti pw st stk

/-- Frame invariant of all riders OTHER than `r`. -/
def OtherInv (p : RProg) (r : Rider1) (st : RSt1) (q : β) : Prop :=
  match r with
  | .spOut => SpChainInv stk p st q ∧ LinkInv contRows stk p.link st q ∧ TypedInv Ti pw acc stk p st q
  | .spL0 | .spL1 | .spL2 | .spEnd =>
      SpOutInv stk p.spOut st q ∧ LinkInv contRows stk p.link st q ∧ TypedInv Ti pw acc stk p st q
  | .link => SpOutInv stk p.spOut st q ∧ SpChainInv stk p st q ∧ TypedInv Ti pw acc stk p st q
  | .zc =>
      SpOutInv stk p.spOut st q ∧ SpChainInv stk p st q ∧ LinkInv contRows stk p.link st q ∧ Ty.AccOkE Ti acc
  | .wire =>
      SpOutInv stk p.spOut st q ∧ SpChainInv stk p st q ∧ LinkInv contRows stk p.link st q

theorem rInv_of_start (hTi : Ti.Ok) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    {spR0 spV0 : List E2} {p : RProg} {st : RSt1} (hs : StShape spR0 spV0 p st) {r : Rider1} {k₀ : ℕ}
    (hready : p.ready r = true) (hget : p.get r = k₀) (hlt : k₀ < r.len) (q : β) :
    (startVal st r k₀ = riderFam Ti pw contRows stk r st q (startPt st r k₀) ∧
      WireAcc Ti acc r ∧ OtherInv Ti pw acc contRows stk p r st q) →
    RInv Ti pw acc contRows stk p st q := by
  rintro ⟨hv, hacc, ho⟩
  cases r with
  | spOut =>
    obtain ⟨hSC, hL, hT⟩ := ho
    refine ⟨?_, hSC, hL, hT⟩
    simp only [RProg.get, Rider1.len] at hget hlt
    unfold SpOutInv
    split_ifs with h0 hlt'
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact frSpOut_nil stk st q hv
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
    · omega
  | spL0 =>
    obtain ⟨hSO, hL, hT⟩ := ho
    refine ⟨hSO, ?_, hL, hT⟩
    simp only [RProg.get, Rider1.len] at hget hlt
    unfold SpChainInv
    rw [ite_eq_left (show p.spL0 < 26 by omega)]
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact (claimTrueB_round (inState 12 (SP.spOf (stk q))) (by norm_num) 12 st.spCl).2
        (frSpL_nil (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 1) 0 st.spCl hs.hspCl q hv)
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
  | spL1 =>
    obtain ⟨hSO, hL, hT⟩ := ho
    refine ⟨hSO, ?_, hL, hT⟩
    simp only [RProg.ready, RProg.get, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hget hlt
    unfold SpChainInv
    rw [ite_eq_right (show ¬ p.spL0 < 26 by omega), ite_eq_left (show p.spL1 < 26 by omega)]
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact (claimTrueB_round (inState 12 (SP.spOf (stk q))) (by norm_num) 12 st.spCl).2
        (frSpL_nil (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 2) 1 st.spCl hs.hspCl q hv)
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
  | spL2 =>
    obtain ⟨hSO, hL, hT⟩ := ho
    refine ⟨hSO, ?_, hL, hT⟩
    simp only [RProg.ready, RProg.get, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hget hlt
    unfold SpChainInv
    rw [ite_eq_right (show ¬ p.spL0 < 26 by omega), ite_eq_right (show ¬ p.spL1 < 26 by omega),
      ite_eq_left (show p.spL2 < 26 by omega)]
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact (claimTrueB_round (inState 12 (SP.spOf (stk q))) (by norm_num) 12 st.spCl).2
        (frSpL_nil (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 3) 2 st.spCl hs.hspCl q hv)
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
  | spEnd =>
    obtain ⟨hSO, hL, hT⟩ := ho
    refine ⟨hSO, ?_, hL, hT⟩
    simp only [RProg.ready, RProg.get, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hget hlt
    unfold SpChainInv
    rw [ite_eq_right (show ¬ p.spL0 < 26 by omega), ite_eq_right (show ¬ p.spL1 < 26 by omega),
      ite_eq_right (show ¬ p.spL2 < 26 by omega), ite_eq_left (show p.spEnd < 8 by omega)]
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact frSpEnd_nil stk st.spCl hs.hspCl q hv
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
  | link =>
    obtain ⟨hSO, hSC, hT⟩ := ho
    refine ⟨hSO, hSC, ?_, hT⟩
    simp only [RProg.get, Rider1.len] at hget hlt
    unfold LinkInv
    split_ifs with h0 hlt'
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact frLink_nil contRows hrows st hs.hkc stk q hv
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
    · omega
  | zc =>
    obtain ⟨hSO, hSC, hL, hAcc⟩ := ho
    refine ⟨hSO, hSC, hL, ?_⟩
    simp only [RProg.get, Rider1.len] at hget hlt
    unfold TypedInv
    rw [ite_eq_left (show p.zc < 20 by omega)]
    refine ⟨hAcc, ?_⟩
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact frZc_nil Ti pw st hs.hτ stk q hv
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv
  | wire =>
    obtain ⟨hSO, hSC, hL⟩ := ho
    refine ⟨hSO, hSC, hL, ?_⟩
    simp only [RProg.ready, RProg.get, Rider1.len, beq_iff_eq] at hready hget hlt
    unfold TypedInv
    rw [ite_eq_right (show ¬ p.zc < 20 by omega), ite_eq_left (show p.wire < 21 by omega)]
    refine ⟨hacc, ?_⟩
    split_ifs with h0
    · have hk0 : k₀ = 0 := by omega
      subst hk0
      simp only [startVal, startPt, riderFam, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hv
      exact frWire_nil Ti hTi pw st (hs.hrx hready).1 stk q hv
    · have hgt : 0 < k₀ := by omega
      simp only [startVal, startPt, riderFam, gt_iff_lt, hgt, ↓reduceIte] at hv; exact hv

/-- After a non-final segment of rider `r` (`0 < k' < r.len`), `RInv (p.set r k') (st.setHeld r b pt)`
implies `b = riderFam r st q pt` and `OtherInv p r st q`. -/
theorem start_of_rInv_mid {p : RProg} {st : RSt1} {r : Rider1} {b : E2} {pt : List E2} {k' : ℕ}
    (hready : p.ready r = true) (h0 : 0 < k') (hlt : k' < r.len) (q : β)
    (h : RInv Ti pw acc contRows stk (p.set r k') (st.setHeld r b pt) q) :
    b = riderFam Ti pw contRows stk r st q pt ∧
      WireAcc Ti acc r ∧ OtherInv Ti pw acc contRows stk p r st q := by
  obtain ⟨hSO, hSC, hL, hT⟩ := h
  cases r with
  | spOut =>
    simp only [Rider1.len] at hlt
    have hb : b = frSpOut stk st q pt := by
      simp only [SpOutInv, RProg.set, show k' ≠ 0 by omega, ↓reduceIte, hlt, RSt1.setHeld] at hSO
      exact hSO
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpChainInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSC ⊢; exact hSC
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | spL0 =>
    simp only [RProg.ready, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hlt
    have hb : b = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 1) st.spCl q pt := by
      simp only [SpChainInv, RProg.set, hlt, ↓reduceIte, show k' ≠ 0 by omega, RSt1.setHeld] at hSC
      exact hSC
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | spL1 =>
    simp only [RProg.ready, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hlt
    have hb : b = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 2) st.spCl q pt := by
      simp only [SpChainInv, RProg.set, show ¬ p.spL0 < 26 by omega, hlt, ↓reduceIte,
        show k' ≠ 0 by omega, RSt1.setHeld] at hSC
      exact hSC
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | spL2 =>
    simp only [RProg.ready, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hlt
    have hb : b = frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) 3) st.spCl q pt := by
      simp only [SpChainInv, RProg.set, show ¬ p.spL0 < 26 by omega, show ¬ p.spL1 < 26 by omega,
        hlt, ↓reduceIte, show k' ≠ 0 by omega, RSt1.setHeld] at hSC
      exact hSC
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | spEnd =>
    simp only [RProg.ready, Rider1.len, Bool.and_eq_true, beq_iff_eq] at hready hlt
    have hb : b = frSpEnd stk st.spCl q pt := by
      simp only [SpChainInv, RProg.set, show ¬ p.spL0 < 26 by omega, show ¬ p.spL1 < 26 by omega,
        show ¬ p.spL2 < 26 by omega, hlt, ↓reduceIte, show k' ≠ 0 by omega, RSt1.setHeld] at hSC
      exact hSC
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | link =>
    simp only [Rider1.len] at hlt
    have hb : b = frLink contRows st stk q pt := by
      simp only [LinkInv, RProg.set, show k' ≠ 0 by omega, hlt, ↓reduceIte, RSt1.setHeld] at hL
      exact hL
    refine ⟨hb, trivial, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [SpChainInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSC ⊢; exact hSC
    · simp only [TypedInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hT ⊢; exact hT
  | zc =>
    simp only [Rider1.len] at hlt
    have hzt : Ty.AccOkE Ti acc ∧ b = frZc Ti pw st stk q pt := by
      simp only [TypedInv, RProg.set, hlt, ↓reduceIte, show k' ≠ 0 by omega, RSt1.setHeld] at hT
      exact hT
    refine ⟨hzt.2, trivial, ?_, ?_, ?_, hzt.1⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [SpChainInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSC ⊢; exact hSC
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL
  | wire =>
    simp only [RProg.ready, Rider1.len, beq_iff_eq] at hready hlt
    have hwt : Ty.AccOkE Ti acc ∧ b = frWire Ti pw st stk q pt := by
      simp only [TypedInv, RProg.set, show ¬ p.zc < 20 by omega, hlt, ↓reduceIte,
        show k' ≠ 0 by omega, RSt1.setHeld] at hT
      exact hT
    refine ⟨hwt.2, hwt.1, ?_, ?_, ?_⟩
    · simp only [SpOutInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSO ⊢; exact hSO
    · simp only [SpChainInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hSC ⊢; exact hSC
    · simp only [LinkInv, RProg.set, RSt1.setHeld, reduceCtorEq, ↓reduceIte] at hL ⊢; exact hL

end Invariant

/-! ## `endProg1` spec for all 8 riders and generic `runSegs_spec` -/

section SegSpecs

variable {β : Type} [Finite β] {C : List Ev → Set β}

private theorem stShape_spL_upd {spR0 spV0 : List E2} {p : RProg} {st : RSt1}
    (hs : StShape spR0 spV0 p st) {r : Rider1} (hr : r = .spL0 ∨ r = .spL1 ∨ r = .spL2)
    {nxt : KClaim E2} (hnxt : ClaimShapeB 12 nxt) :
    StShape spR0 spV0 (p.set r r.len) { st with spCl := nxt } := by
  refine ⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hnxt,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r' h1 h2
    have hne : r' ≠ r := by rintro rfl; rw [set_get_eq] at h2; omega
    rw [set_get_ne p r r' r.len hne] at h1 h2 ⊢
    exact hs.hHeld r' h1 h2
  · intro h; rcases hr with rfl | rfl | rfl <;> exact hs.hspOm h
  · intro h; rcases hr with rfl | rfl | rfl <;> exact hs.hlkPt h
  · intro h; rcases hr with rfl | rfl | rfl <;> exact hs.hrx h
  · intro h; rcases hr with rfl | rfl | rfl <;> exact hs.hry h

private theorem spL_quad_esc {t0 t1 t2 a0 a1 a2 : E2} {P : Prop}
    (hq : ¬ ((t0 = a0 ∧ t1 = a1 ∧ t2 = a2) ∧ P)) :
    avgE (fun c ↦ indE (powOK gC2 c ∧
      (t0 + e2OfE c * (t1 + e2OfE c * t2) = a0 + e2OfE c * (a1 + e2OfE c * a2) ∧ P))) ≤
    errG gC2 2 := by
  by_cases hP : P
  · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
      (quad_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hP⟩)
  · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hP heq.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

private noncomputable def spLEndF (cl : KClaim E2) (pt t : List E2) : E2 :=
  eqPre cl.point (pt.take 15) *
    dotF ((eqKernelF (pt.drop 15)).take keccakBits) cl.weights *
    (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)

private noncomputable def spLNxt (pt t : List E2) (beta : E2) : KClaim E2 :=
  ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pt.take 15,
    linearTransposeF (batchWF (pt.drop 15) beta)⟩

private noncomputable def endProg1_spL_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (stk : β → Stack) (R : β → Prop) (Fh : β → E2) (μ lv2 : E2)
    {spR0 spV0 : List E2} (p : RProg) (st : RSt1) (hs : StShape spR0 spV0 p st)
    (pt : List E2) (hpt : pt.length = 26)
    (r : Rider1) (step : ℕ)
    (hr : (r = .spL0 ∧ step = 0) ∨ (r = .spL1 ∧ step = 1) ∨ (r = .spL2 ∧ step = 2))
    (hready : p.ready r = true) :
    Spec (endProg1 Ti pw acc contRows r pt st)
      (Doomed C (fun q ↦ lv2 = Fh q + μ * riderFam Ti pw contRows stk r st q pt ∧
        OtherInv Ti pw acc contRows stk p r st q ∧ R q))
      (fun er h ↦ StShape spR0 spV0 (p.set r r.len) er.2 ∧
        Doomed C (fun q ↦ lv2 + μ * er.1 = Fh q ∧
          RInv Ti pw acc contRows stk (p.set r r.len) er.2 q ∧ R q) h) εS 0 0 := by
  have hProg : endProg1 Ti pw acc contRows r pt st =
      (e2Reads 3 >>= fun t ↦ e2Sample gC2 >>= fun beta ↦
        pure (spLEndF st.spCl pt t, { st with spCl := spLNxt pt t beta })) := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine Spec.congr hProg.symm ?_
  have hFam : riderFam Ti pw contRows stk r st =
      frSpL (fun q ↦ statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) st.spCl := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hpr : (pt.take 15).length = 15 := by simp [hpt]
  have hpp : (pt.drop 15).length = 11 := by simp [hpt]
  refine (e2ReadsSpecN hst _ zero_le 3 (by norm_num)).bind' fun t ↦ ?_
  refine ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard (g := gC2)
    (fun q ↦ (t.getD 0 0 = TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 0 (pt.drop 15) ∧
      t.getD 1 0 = TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 1 (pt.drop 15) ∧
      t.getD 2 0 = TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 2 (pt.drop 15)) ∧
      (lv2 + μ * spLEndF st.spCl pt t = Fh q ∧ OtherInv Ti pw acc contRows stk p r st q ∧ R q))
    (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
      TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 0 (pt.drop 15) +
        b * (TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 1 (pt.drop 15) +
          b * TkB (statesOfB (inState 12 (SP.spOf (stk q))) (step + 1)) 12 (pt.take 15) 2 (pt.drop 15)) ∧
      (lv2 + μ * spLEndF st.spCl pt t = Fh q ∧ OtherInv Ti pw acc contRows stk p r st q ∧ R q))
    (errG gC2 2)
    (fun _ hq ↦ spL_quad_esc hq)
    errG_c2).mono
    (fun _ hd ↦ Doomed.mono (split1Cross _ Fh (riderFam Ti pw contRows stk r st · pt) μ lv2 (spLEndF st.spCl pt t) hd.2)
      fun q ⟨ht, hfh, ho, hRq⟩ ↦ ⟨hfh, by rw [hFam]; exact frSpL_full _ st.spCl hs.hspCl q pt t hpt ht, ho, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun beta ↦ ?_
  have hnxt : ClaimShapeB 12 (spLNxt pt t beta) := ⟨hpr, linearTransposeF_length _⟩
  refine (Spec.ret (spLEndF st.spCl pt t, { st with spCl := spLNxt pt t beta })).mono (fun _ hd ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ⟨stShape_spL_upd hs (by rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) hnxt,
    Doomed.mono hd fun q ⟨hfh, hri, hRq⟩ ↦ ?_⟩
  obtain ⟨hSO, hSC, hL, hT⟩ := hri
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [RProg.ready, Bool.and_eq_true, beq_iff_eq] at hready
    simp only [SpChainInv, RProg.set, Rider1.len, show ¬ (26 : ℕ) < 26 by omega,
      hready.1.1.2, show (0 : ℕ) < 26 by omega, ↓reduceIte, ClaimTrueB, spLNxt] at hSC
    have hbatch := batch_eqB (statesOfB (inState 12 (SP.spOf (stk q))) 1) 12 (pt.take 15) (pt.drop 15) hpp beta
    simp only [Nat.reduceAdd, OtherInv]
    refine ⟨Eq.trans hSC hbatch.symm, hfh, ⟨?_, ?_, ?_⟩, hRq⟩
    · dsimp only [SpOutInv, RProg.set, frSpOut] at hSO ⊢; exact hSO
    · dsimp only [LinkInv, RProg.set, frLink] at hL ⊢; exact hL
    · dsimp only [TypedInv, RProg.set, frZc, frWire] at hT ⊢; exact hT
  · simp only [RProg.ready, Bool.and_eq_true, beq_iff_eq] at hready
    simp only [SpChainInv, RProg.set, Rider1.len, show ¬ p.spL0 < 26 by omega,
      show ¬ (26 : ℕ) < 26 by omega, hready.1.2, show (0 : ℕ) < 26 by omega, ↓reduceIte, ClaimTrueB, spLNxt] at hSC
    have hbatch := batch_eqB (statesOfB (inState 12 (SP.spOf (stk q))) 2) 12 (pt.take 15) (pt.drop 15) hpp beta
    simp only [Nat.reduceAdd, OtherInv]
    refine ⟨Eq.trans hSC hbatch.symm, hfh, ⟨?_, ?_, ?_⟩, hRq⟩
    · dsimp only [SpOutInv, RProg.set, frSpOut] at hSO ⊢; exact hSO
    · dsimp only [LinkInv, RProg.set, frLink] at hL ⊢; exact hL
    · dsimp only [TypedInv, RProg.set, frZc, frWire] at hT ⊢; exact hT
  · simp only [RProg.ready, Bool.and_eq_true, beq_iff_eq] at hready
    simp only [SpChainInv, RProg.set, Rider1.len, show ¬ p.spL0 < 26 by omega,
      show ¬ p.spL1 < 26 by omega, show ¬ (26 : ℕ) < 26 by omega,
      hready.2, show (0 : ℕ) < 8 by omega, ↓reduceIte, ClaimTrueB, spLNxt] at hSC
    have hbatch := batch_eqB (statesOfB (inState 12 (SP.spOf (stk q))) 3) 12 (pt.take 15) (pt.drop 15) hpp beta
    simp only [Nat.reduceAdd, OtherInv]
    refine ⟨Eq.trans hSC hbatch.symm, hfh, ⟨?_, ?_, ?_⟩, hRq⟩
    · dsimp only [SpOutInv, RProg.set, frSpOut] at hSO ⊢; exact hSO
    · dsimp only [LinkInv, RProg.set, frLink] at hL ⊢; exact hL
    · dsimp only [TypedInv, RProg.set, frZc, frWire] at hT ⊢; exact hT

/-- Soundness of `endProg1` for EVERY rider `r : Rider1`. -/
noncomputable def endProg1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (R : β → Prop) (Fh : β → E2) (μ lv2 : E2)
    {spR0 spV0 : List E2} (p : RProg) (st : RSt1) (hs : StShape spR0 spV0 p st)
    (r : Rider1) (pt : List E2) (hpt : pt.length = r.len) (hready : p.ready r = true) :
    Spec (endProg1 Ti pw acc contRows r pt st)
      (Doomed C (fun q ↦ lv2 = Fh q + μ * riderFam Ti pw contRows stk r st q pt ∧
        WireAcc Ti acc r ∧ OtherInv Ti pw acc contRows stk p r st q ∧ R q))
      (fun er h ↦ StShape spR0 spV0 (p.set r r.len) er.2 ∧
        Doomed C (fun q ↦ lv2 + μ * er.1 = Fh q ∧
          RInv Ti pw acc contRows stk (p.set r r.len) er.2 q ∧ R q) h) εS 0 0 := by
  cases r with
  | spOut =>
    simp only [endProg1, Rider1.len] at hpt ⊢
    refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun cout ↦ ?_
    let endF := midWtB (st.spSl.take 3) (st.spSl.drop 3) pt * cout
    refine (Spec.ret (endF, { st with spOmPt := pt, spCout := cout })).mono (fun _ hd ↦ ?_)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
      fun r' h1 h2 ↦ by
        have hne : r' ≠ .spOut := by
          rintro rfl; simp only [RProg.set, RProg.get, Rider1.len] at h2; omega
        rw [set_get_ne p .spOut r' 8 hne] at h1 h2 ⊢; exact hs.hHeld r' h1 h2,
      fun _ ↦ hpt, hs.hlkPt, hs.hrx, hs.hry⟩,
      Doomed.mono (split1Cross _ Fh (frSpOut stk st · pt) μ lv2 endF hd) fun q ⟨hfh, ⟨hSO, hSC, hL, hT⟩, hRq⟩ ↦ ?_⟩
    simp only [SpOutInv, RProg.set, show (8 : ℕ) ≠ 0 by omega, show ¬ (8 : ℕ) < 8 by omega, ↓reduceIte] at hSO
    exact ⟨hfh, frSpOut_full stk st q pt cout hs.hspR hpt hSO, trivial, ⟨hSC, hL, hT⟩, hRq⟩
  | spL0 =>
    exact (endProg1_spL_spec hst hcard Ti pw acc contRows stk R Fh μ lv2 p st hs pt hpt .spL0 0
      (Or.inl ⟨rfl, rfl⟩) hready).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3⟩ ↦ ⟨h1, trivial, h2, h3⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | spL1 =>
    exact (endProg1_spL_spec hst hcard Ti pw acc contRows stk R Fh μ lv2 p st hs pt hpt .spL1 1
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) hready).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3⟩ ↦ ⟨h1, trivial, h2, h3⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | spL2 =>
    exact (endProg1_spL_spec hst hcard Ti pw acc contRows stk R Fh μ lv2 p st hs pt hpt .spL2 2
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) hready).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3⟩ ↦ ⟨h1, trivial, h2, h3⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | spEnd =>
    simp only [endProg1, Rider1.len, RProg.ready, Bool.and_eq_true, beq_iff_eq] at hpt hready ⊢
    refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun vSp ↦ ?_
    let bc : BitClaim :=
      ⟨st.spCl.point.take 12 ++ pt ++ bitsF 2 2,
        (List.range 64).map fun z ↦ spWtB (st.spCl.point.drop 12) st.spCl.weights pt z, vSp⟩
    refine (Spec.ret (vSp, { st with spFrob := bc })).mono (fun _ hd ↦ ?_)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
      fun r' h1 h2 ↦ by
        have hne : r' ≠ .spEnd := by
          rintro rfl; simp only [RProg.set, RProg.get, Rider1.len] at h2; omega
        rw [set_get_ne p .spEnd r' 8 hne] at h1 h2 ⊢; exact hs.hHeld r' h1 h2,
      hs.hspOm, hs.hlkPt, hs.hrx, hs.hry⟩,
      Doomed.mono (split1Cross _ Fh (frSpEnd stk st.spCl · pt) μ lv2 vSp hd) fun q ⟨hfh, ⟨hSO, hSC, hL, hT⟩, hRq⟩ ↦ ?_⟩
    simp only [SpChainInv, RProg.set, show ¬ p.spL0 < 26 by omega, show ¬ p.spL1 < 26 by omega,
      show ¬ p.spL2 < 26 by omega, show ¬ (8 : ℕ) < 8 by omega, ↓reduceIte] at hSC
    exact ⟨hfh, frSpEnd_full stk st.spCl hs.hspCl q pt vSp hpt hSC, trivial, ⟨hSO, hL, hT⟩, hRq⟩
  | link =>
    simp only [endProg1, Rider1.len] at hpt ⊢
    refine (e2ReadsSpecN hst _ zero_le 4 (by norm_num)).bind' fun vals ↦ ?_
    let endF := contShiftF contRows (st.kchal.take 12) pt * vals.getD 0 0 +
      eqEvalF (st.kchal.take 12) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)
    refine (Spec.ret (endF, { st with lkPt := pt, lkVals := vals })).mono (fun _ hd ↦ ?_)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
      fun r' h1 h2 ↦ by
        have hne : r' ≠ .link := by
          rintro rfl; simp only [RProg.set, RProg.get, Rider1.len] at h2; omega
        rw [set_get_ne p .link r' 12 hne] at h1 h2 ⊢; exact hs.hHeld r' h1 h2,
      hs.hspOm, fun _ ↦ hpt, hs.hrx, hs.hry⟩,
      Doomed.mono (split1Cross _ Fh (frLink contRows st stk · pt) μ lv2 endF hd.2)
        fun q ⟨hfh, ⟨hSO, hSC, hL, hT⟩, hRq⟩ ↦ ?_⟩
    simp only [LinkInv, RProg.set, show (12 : ℕ) ≠ 0 by omega, show ¬ (12 : ℕ) < 12 by omega, ↓reduceIte] at hL
    exact ⟨hfh, frLink_full contRows hnd hrows st hs.hkc stk q pt vals hpt hL, trivial, ⟨hSO, hSC, hT⟩, hRq⟩
  | zc =>
    simp only [endProg1, Rider1.len, RProg.ready, beq_iff_eq] at hpt hready ⊢
    refine (e2ReadsSpecN hst _ zero_le 3 (by norm_num)).bind' fun v ↦ ?_
    by_cases hv : v.length = 3
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    let endF := eqPre st.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0)
    let R' : β → Prop := fun q ↦ lv2 + μ * endF = Fh q ∧
      OtherInv Ti pw acc contRows stk p .zc st q ∧ R q
    refine ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard (g := Ty.gGamma)
      (fun q ↦ v = Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) pt ∧ R' q)
      (fun γ q ↦ Ty.wBatchE γ v =
        Ty.wBatchE γ (Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) pt) ∧ R' q)
      (errG Ty.gGamma 2)
      (fun q hq ↦ by
        by_cases hRq : R' q
        · have hne : v ≠ Ty.vals3 Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q))) pt :=
            fun he ↦ hq ⟨he, hRq⟩
          exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, h.2.1⟩).trans
            (Ty.gamma_escapeE (by norm_num) hv (by simp [Ty.vals3]) hne)
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hRq h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le))
      errG_gamma_S).mono
      (fun _ hd ↦ Doomed.mono (split1Cross _ Fh (frZc Ti pw st stk · pt) μ lv2 endF hd.2)
        fun q ⟨hvq, hfh, ho, hRq⟩ ↦ ⟨hfh, frZc_full Ti pw st hs.hτ stk q pt v hpt hvq, trivial, ho, hRq⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (Spec.ret (endF, { st with rx := pt, abc := v, γ := γ })).mono (fun _ hd ↦ ?_)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
      fun r' h1 h2 ↦ by
        have hne : r' ≠ .zc := by
          rintro rfl; simp only [RProg.set, RProg.get, Rider1.len] at h2; omega
        rw [set_get_ne p .zc r' 20 hne] at h1 h2 ⊢; exact hs.hHeld r' h1 h2,
      hs.hspOm, hs.hlkPt, fun _ ↦ ⟨hpt, hv⟩, hs.hry⟩,
      Doomed.mono hd fun q ⟨hfh, ⟨hSO, hSC, hL, hT⟩, hRq⟩ ↦ ?_⟩
    simp only [TypedInv, RProg.set, show ¬ (20 : ℕ) < 20 by omega, hready, ↓reduceIte] at hT
    exact ⟨hT.2, hfh, ⟨hSO, hSC, hL, hT.1⟩, hRq⟩
  | wire =>
    simp only [endProg1, Rider1.len, RProg.ready, beq_iff_eq] at hpt hready ⊢
    have hrx : st.rx.length = 20 := (hs.hrx hready).1
    refine (e2ReadsSpecN hst _ zero_le 4 (by norm_num)).bind' fun vs ↦ ?_
    by_cases hvs : vs.length = 4
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hvs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ((e2ReadsSpecN hst _ zero_le 4 (by norm_num)).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun rv ↦ ?_
    by_cases hrv : rv.length = 4
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hrv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    let endF := Ty.wGE st.γ vs * (sumF rv + Ty.virtE Ti pw pt)
    let Mpost : List Ev → Prop := Doomed C fun q ↦ lv2 + μ * endF = Fh q ∧
      Ty.RegsE Ti Ty.L6 pw pt rv (Ty.toPair (stk q)) ∧
      OtherInv Ti pw acc contRows stk p .wire st q ∧ R q
    have hMkeep : ∀ h₀ l, (Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (st.rx ++ pt) vs).Reach h₀ l →
        Mpost h₀ → Mpost (h₀ ++ l) := fun h₀ l hr hm ↦ by
      have hc : commits l = [] :=
        VerifierProgram.NoCommit.reach_commits (nc_accProgE _ _ _ _ _ _) hr
      intro q hq
      rw [hst h₀ l hc] at hq
      exact hm q hq
    refine ((Ty.accSpecQE Ti.Q Ti.lay (yIn := acc.2) acc.1 (st.rx ++ pt) vs haccLen
        (by rw [List.length_append, hrx, hpt]) hvs Mpost hMkeep errG_kappa_S errG_t_S).mono
      (fun _ hd ↦ by
        by_cases hg : Ty.AccGoodE acc.2 acc.1 Ti.Q Ti.lay vs (st.rx ++ pt)
        · refine Or.inr (Doomed.mono (split1Cross _ Fh (frWire Ti pw st stk · pt) μ lv2 endF hd.2)
            fun q ⟨hfh, hreg, ho, hRq⟩ ↦ ?_)
          have hV : Ty.VsTrueE Ti (st.rx ++ pt) vs := fun o ho' ↦ by
            have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
            rw [Ty.deltaE, sub_eq_zero] at h0; exact h0
          exact ⟨hfh, frWire_full Ti hTi pw st stk q pt vs rv hpt hrv hV hreg, hg.1, ho, hRq⟩
        · exact Or.inl hg)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
    refine (Spec.ret (endF, { st with ry := pt, vs := vs, rv := rv })).mono (fun _ hd ↦ ?_)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ⟨⟨hs.hτ, hs.hspR, hs.hspV, hs.hspSl, hs.hkc, hs.hspR_eq, hs.hspV_eq, hs.hspCl,
      fun r' h1 h2 ↦ by
        have hne : r' ≠ .wire := by
          rintro rfl; simp only [RProg.set, RProg.get, Rider1.len] at h2; omega
        rw [set_get_ne p .wire r' 21 hne] at h1 h2 ⊢; exact hs.hHeld r' h1 h2,
      hs.hspOm, hs.hlkPt, hs.hrx, fun _ ↦ ⟨hpt, hvs, hrv⟩⟩,
      Doomed.mono hd fun q ⟨hfh, ⟨hSO, hSC, hL, hT⟩, hRq⟩ ↦ ?_⟩
    simp only [TypedInv, RProg.set, show ¬ p.zc < 20 by omega, show ¬ (21 : ℕ) < 21 by omega, ↓reduceIte] at hT
    exact ⟨hfh, hT, ⟨hSO, hSC, hL⟩, hRq⟩

/-- Generic soundness of `runSegs` over any list of segments `ss`. -/
noncomputable def runSegs_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (R : β → Prop)
    {Fh : β → List E2 → E2} {dh nh : ℕ} (hFh : PlainFamilyF Fh dh nh)
    {count g : ℕ} (h2 : 2 ≤ count) (hcd : dh ≤ count - 1) (hg : g ≤ 64)
    (he : ((1 : ℕ) : ℝ≥0∞) * errG g (count - 1) + 0 ≤ εS)
    {spR0 spV0 : List E2} :
    ∀ (ss : List Seg) (p p' : RProg) (accH : List E2) (cv : E2) (st : RSt1),
      p.steps ss = some p' →
      RProg.segsDegOK dh ss = true →
      accH.length + (ss.map Seg.rounds).sum ≤ nh →
      StShape spR0 spV0 p st →
      Spec (runSegs Ti pw acc contRows count g ss cv st)
        (Doomed C (fun q ↦ cv = Fh q accH ∧ RInv Ti pw acc contRows stk p st q ∧ R q))
        (fun res h ↦ res.1.length = (ss.map Seg.rounds).sum ∧ StShape spR0 spV0 p' res.2.2 ∧
          Doomed C (fun q ↦ res.2.1 = Fh q (accH ++ res.1) ∧
            RInv Ti pw acc contRows stk p' res.2.2 q ∧ R q) h) εS 0 0
  | [], p, p', accH, cv, st, hsteps, _, _, hs => by
    simp only [RProg.steps, Option.some.injEq] at hsteps
    subst hsteps
    exact (Spec.ret ([], cv, st)).mono
      (fun _ hd ↦ ⟨rfl, hs, by simpa using hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | .plain m :: rest, p, p', accH, cv, st, hsteps, hdeg, hlen, hs => by
    simp only [RProg.steps, RProg.step, Option.bind_some] at hsteps
    simp only [RProg.segsDegOK, List.all_cons, Bool.true_and] at hdeg
    simp only [List.map_cons, Seg.rounds, List.sum_cons] at hlen ⊢
    unfold runSegs
    refine (sumcheckGSpec (T := 0) hst hcard (fun q ↦ RInv Ti pw acc contRows stk p st q ∧ R q)
      (plain_mono hFh hcd le_rfl) h2 le_rfl hg he m accH cv (by omega)).bind' fun lv ↦ ?_
    by_cases hlv : lv.1.length = m
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R hFh h2 hcd hg he
      rest p p' (accH ++ lv.1) lv.2 st hsteps hdeg (by simp [hlv]; omega) hs).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
    exact (Spec.ret (lv.1 ++ r.1, r.2.1, r.2.2)).mono
      (fun _ hd ↦ ⟨by simp [hlv, hd.1], hd.2.1, by simpa [List.append_assoc] using hd.2.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | .ride r k₀ m false :: rest, p, p', accH, cv, st, hsteps, hdeg, hlen, hs => by
    simp only [RProg.steps, RProg.step] at hsteps
    split_ifs at hsteps with hcond
    swap
    · simp at hsteps
    simp only [Option.bind_some] at hsteps
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hready, hget⟩, hm0⟩, hlt⟩ := hcond
    simp only [RProg.segsDegOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    obtain ⟨hrdeg, hdeg'⟩ := hdeg
    simp only [List.map_cons, Seg.rounds, List.sum_cons] at hlen ⊢
    have hstPt : (startPt st r k₀).length = k₀ := hs.startPt_len hget (by omega)
    have hFr : PlainFamilyF (riderFam Ti pw contRows stk r st) r.deg r.len :=
      riderFam_plain Ti pw contRows stk hs r
    let Frame : β → Prop := fun q ↦
      WireAcc Ti acc r ∧ OtherInv Ti pw acc contRows stk p r st q ∧ R q
    unfold runSegs
    refine ((join1Spec (T := 0) hst hcard (g := gC1) (by norm_num) cv (startVal st r k₀)
      (fun q ↦ Fh q accH) (fun q ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀))
      Frame errG_c1).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hfh, hsv, hfr, ho, hRq⟩ ↦
        ⟨hfh, rInv_of_start Ti pw acc contRows stk hTi hrows hs hready hget (by omega) q ⟨hsv, hfr, ho⟩, hRq⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun μ ↦ ?_
    have hFhS : PlainFamilyF (fun q a ↦ Fh q (accH ++ a)) dh m :=
      plain_mono (plain_shift hFh accH) le_rfl (by omega)
    have hFrS : PlainFamilyF (fun q a ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀ ++ a)) r.deg m :=
      plain_mono (plain_shift hFr (startPt st r k₀)) le_rfl (by omega)
    have hComb : PlainFamilyF (comb1 (fun q a ↦ Fh q (accH ++ a))
        (fun q a ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀ ++ a)) μ []) dh m :=
      comb1_plain hFhS hFrS hrdeg (by simp) μ
    refine ((sumcheckGSpec (T := 0) hst hcard Frame (plain_mono hComb hcd le_rfl) h2 le_rfl hg he
      m [] (cv + μ * startVal st r k₀) (by simp)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hfr⟩ ↦ ⟨by simpa [comb1] using hv, hfr⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
    by_cases hlv : lv.1.length = m
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
    let st' := st.setHeld r b (startPt st r k₀ ++ lv.1)
    have hs' : StShape spR0 spV0 (p.set r (k₀ + m)) st' :=
      hs.setHeld_ok (by rw [List.length_append, hstPt, hlv]) hlt
    refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R hFh h2 hcd hg he
      rest (p.set r (k₀ + m)) p' (accH ++ lv.1) (lv.2 + μ * b) st' hsteps hdeg'
      (by simp [hlv]; omega) hs').mono
      (fun _ hd ↦ Doomed.mono (split1Cross Frame (fun q ↦ Fh q (accH ++ lv.1))
          (fun q ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀ ++ lv.1)) μ lv.2 b
          (Doomed.mono hd fun q ⟨hv, hfr⟩ ↦ ⟨by simpa [comb1] using hv, hfr⟩))
        fun q ⟨hfh, hri, hRq⟩ ↦ by
          obtain ⟨hb, hacc', ho'⟩ := start_of_rInv_mid Ti pw acc contRows stk hready (by omega) hlt q hri
          exact ⟨hfh, hb, hacc', ho', hRq⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
    exact (Spec.ret (lv.1 ++ res.1, res.2.1, res.2.2)).mono
      (fun _ hd ↦ ⟨by simp [hlv, hd.1], hd.2.1, by simpa [List.append_assoc] using hd.2.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | .ride r k₀ m true :: rest, p, p', accH, cv, st, hsteps, hdeg, hlen, hs => by
    simp only [RProg.steps, RProg.step] at hsteps
    split_ifs at hsteps with hcond
    swap
    · simp at hsteps
    simp only [Option.bind_some] at hsteps
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hready, hget⟩, hm0⟩, heqLen⟩ := hcond
    simp only [RProg.segsDegOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    obtain ⟨hrdeg, hdeg'⟩ := hdeg
    simp only [List.map_cons, Seg.rounds, List.sum_cons] at hlen ⊢
    have hstPt : (startPt st r k₀).length = k₀ := hs.startPt_len hget (by omega)
    have hFr : PlainFamilyF (riderFam Ti pw contRows stk r st) r.deg r.len :=
      riderFam_plain Ti pw contRows stk hs r
    let Frame : β → Prop := fun q ↦
      WireAcc Ti acc r ∧ OtherInv Ti pw acc contRows stk p r st q ∧ R q
    unfold runSegs
    refine ((join1Spec (T := 0) hst hcard (g := gC1) (by norm_num) cv (startVal st r k₀)
      (fun q ↦ Fh q accH) (fun q ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀))
      Frame errG_c1).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hfh, hsv, hfr, ho, hRq⟩ ↦
        ⟨hfh, rInv_of_start Ti pw acc contRows stk hTi hrows hs hready hget (by omega) q ⟨hsv, hfr, ho⟩, hRq⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun μ ↦ ?_
    have hFhS : PlainFamilyF (fun q a ↦ Fh q (accH ++ a)) dh m :=
      plain_mono (plain_shift hFh accH) le_rfl (by omega)
    have hFrS : PlainFamilyF (fun q a ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀ ++ a)) r.deg m :=
      plain_mono (plain_shift hFr (startPt st r k₀)) le_rfl (by omega)
    have hComb : PlainFamilyF (comb1 (fun q a ↦ Fh q (accH ++ a))
        (fun q a ↦ riderFam Ti pw contRows stk r st q (startPt st r k₀ ++ a)) μ []) dh m :=
      comb1_plain hFhS hFrS hrdeg (by simp) μ
    refine ((sumcheckGSpec (T := 0) hst hcard Frame (plain_mono hComb hcd le_rfl) h2 le_rfl hg he
      m [] (cv + μ * startVal st r k₀) (by simp)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hfr⟩ ↦ ⟨by simpa [comb1] using hv, hfr⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
    by_cases hlv : lv.1.length = m
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    have hptFull : (startPt st r k₀ ++ lv.1).length = r.len := by simp [hstPt, hlv, heqLen]
    refine ((endProg1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R
        (fun q ↦ Fh q (accH ++ lv.1)) μ lv.2 p st hs r (startPt st r k₀ ++ lv.1) hptFull hready).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hfr⟩ ↦ ⟨by simpa [comb1] using hv, hfr⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun er ↦ ?_
    by_cases hs' : StShape spR0 spV0 (p.set r r.len) er.2
    swap
    · exact Spec.dead.mono (fun _ hd ↦ hs' hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R hFh h2 hcd hg he
      rest (p.set r r.len) p' (accH ++ lv.1) (lv.2 + μ * er.1) er.2 hsteps hdeg'
      (by simp [hlv]; omega) hs').mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
    exact (Spec.ret (lv.1 ++ res.1, res.2.1, res.2.2)).mono
      (fun _ hd ↦ ⟨by simp [hlv, hd.1], hd.2.1, by simpa [List.append_assoc] using hd.2.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end SegSpecs

/-! ## Layers, preamble, `treeEndFrob6`, and top-level `rideBodyH1_doom` -/

section TopSpec

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- Preamble spec for `preRidersProg`: sets up `StShape st.spR st.spV RProg.init` and `RInv ... RProg.init`. -/
noncomputable def preRidersProg_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (contRows : List ℕ) (stk : β → Stack) (R : β → Prop) :
    Spec preRidersProg
      (Doomed C (fun q ↦ V.SGood6At contRows (stk q) ∧
        Ty.TGoodE Ti Ty.L6 pw (Ty.toPair (stk q)) ∧ Ty.AccOkE Ti acc ∧ R q))
      (fun st h ↦ StShape st.spR st.spV RProg.init st ∧
        Doomed C (fun q ↦ RInv Ti pw acc contRows stk RProg.init st q ∧
          (∀ l < 25, stepMleK 12 st.spR (SP.yOf (stk q) l) = st.spV.getD l 0) ∧ R q) h) εS 0 0 := by
  unfold preRidersProg
  let R1 : β → Prop := fun q ↦ V.SGood6At contRows (stk q) ∧ Ty.AccOkE Ti acc ∧ R q
  refine ((zeroSpecE2 (T := 0) hst hcard (g := Ty.gTau) (by norm_num)
      (fun q ↦ Ty.deltaZE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) R1
      (n := Lvm.Typed.xVars) (m := Lvm.Typed.xVars - 1) (by norm_num) errG_tau_S).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hS, hAcc, hRq⟩ ↦
      ⟨hS, Ty.wiringRelE_of_zeroOn _ _ hTi.1 _ hz, hAcc, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun τ ↦ ?_
  by_cases hτ : τ.length = 20
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hτ (hd.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let R2 : β → Prop := fun q ↦
    Lvm.KG.SpongeLink 12 contRows (SP.spOf (stk q)) (fun i l ↦ SP.yOf (stk q) l i)
      (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (SP.mOf (stk q)) (SP.xOf (stk q))) ∧
    ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) τ 20 ∧
    Ty.AccOkE Ti acc ∧ R q
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB 12 25 (SP.spOf (stk q)) (SP.yOf (stk q))) R2
      (n := 12 + 8) (m := 11) (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hlk, hzt, hAcc, hRq⟩ ↦
      ⟨hzt, ⟨(valid_of_callDeltaB_zero 12 25 _ _ (by norm_num) hz).1,
        (valid_of_callDeltaB_zero 12 25 _ _ (by norm_num) hz).2, hlk⟩, hAcc, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun spR ↦ ?_
  by_cases hspR : spR.length = 12
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hspR (hd.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((e2ReadsSpecN hst _ zero_le 25 (by norm_num)).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun spV ↦ ?_
  by_cases hspV : spV.length = 25
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hspV hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let R3 : β → Prop := fun q ↦
    (∀ l < 25, stepMleK 12 spR (SP.yOf (stk q) l) = spV.getD l 0) ∧ R2 q
  let δSp : β → ℕ → E2 := fun q ↦ startDeltaB 12 (inState 12 (SP.spOf (stk q))) spR spV
  refine ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 7 (ZeroAliveF δSp R3 8) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δSp R3 8 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, htied, hR2⟩ ↦ by
      obtain ⟨hout, hmid⟩ := claims_of_zeroOnB 12 (inState 12 (SP.spOf (stk q))) spR spV hz
      exact ⟨callDeltaB_zeroOn 12 25 (SP.spOf (stk q)) (SP.yOf (stk q)) hspR (by norm_num) hout hmid htied, hR2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun spSl ↦ ?_
  by_cases hspSl : spSl.length = 8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hspSl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hslT : (spSl.take 3).length = 3 := by simp [hspSl]
  have hslD : (spSl.drop 3).length = 5 := by simp [hspSl]
  refine ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun spCst ↦ ?_
  let cl0 := firstClaimB spR (spSl.take 3) (spSl.drop 3) spV spCst
  let R4 : β → Prop := fun q ↦
    OpenTrueB 12 (inState 12 (SP.spOf (stk q))) spR (spSl.take 3) (spSl.drop 3) spCst ∧
    ClaimTrueB (statesOfB (inState 12 (SP.spOf (stk q))) 0) 12 cl0 ∧
    (∀ l < 25, stepMleK 12 spR (SP.yOf (stk q) l) = spV.getD l 0) ∧
    ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (Ty.zE Ti Ty.L6 pw (Ty.toPair (stk q)))) τ 20 ∧
    Ty.AccOkE Ti acc ∧ R q
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ ksDeltaF 12 10 contRows (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x)
        (SP.mOf (stk q)) (SP.xOf (stk q))) R4
      (n := 17) (m := 16) le_rfl errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hop, hct, htied, hzt, hAcc, hRq⟩ ↦
      ⟨hspSl.le, by
        have h0 := zeroOn_of_firstB 12 (inState 12 (SP.spOf (stk q))) hspR hslT hslD hspV spCst hop hct
        rwa [List.take_append_drop] at h0,
      htied, spongeLink_of_zeroF 12 10 contRows _ _ _ _ hz, hzt, hAcc, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kchal ↦ ?_
  by_cases hkc : kchal.length = 17
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hkc (hd.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let st0 : RSt1 :=
    { τ := τ, spR := spR, spV := spV, spSl := spSl, spCst := spCst, kchal := kchal, spCl := cl0 }
  refine (Spec.ret st0).mono (fun _ hd ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ⟨⟨hτ, hspR, hspV, hspSl, hkc, rfl, rfl, firstClaimB_shape spCst hspR hslT,
    fun r h1 _ ↦ by cases r <;> simp [RProg.init, RProg.get] at h1,
    fun h ↦ by simp [RProg.init] at h,
    fun h ↦ by simp [RProg.init] at h,
    fun h ↦ by simp [RProg.init] at h,
    fun h ↦ by simp [RProg.init] at h⟩,
    Doomed.mono hd.2 fun q ⟨⟨hSO, hSC, hL, hT⟩, htied, hRq⟩ ↦ ?_⟩
  simp only [SpOutInv, SpChainInv, LinkInv, TypedInv, RProg.init, ↓reduceIte,
    show (0 : ℕ) < 26 by omega, show (0 : ℕ) < 20 by omega] at hSO hSC hL hT
  exact ⟨hL, hSO, hSC, htied, hT.2, hT.1, hRq⟩

open Classical in
/-- Soundness of `layer0RH1` (`L = 0` with `l0Plan`, 3 vacuous rounds, and `layerTailT`). -/
noncomputable def layer0RH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (R : β → Prop) (Tq : β → States1)
    (claim : KClaim E2) (hshape : ClaimShapeT 18 claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0)
    {spR0 spV0 : List E2} (p p' : RProg) (st : RSt1)
    (hsteps : p.steps l0Plan = some p') (hs : StShape spR0 spV0 p st) :
    Spec (layer0RH1 Ti pw acc contRows claim st)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) 0) 18 claim ∧
        RInv Ti pw acc contRows stk p st q ∧ R q))
      (fun r h ↦ ClaimShapeT 18 r.1 ∧ StShape spR0 spV0 p' r.2 ∧
        Doomed C (fun q ↦ ClaimTrueT (Tq q) 18 r.1 ∧
          RInv Ti pw acc contRows stk p' r.2 q ∧ R q) h) εS 0 0 := by
  unfold layer0RH1
  refine ((packGNSpec (T := 0) hst hcard (fun q ↦ RInv Ti pw acc contRows stk p st q ∧ R q)
      (EqFamilyF.mono (FPT_eqFamily 18 claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaST 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hri, hRq⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) 0 18 claim hshape.1 hv, hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 18
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hshape.1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hFxP := FXT_plainFamily 18 claim.weights Tq vp.2 1
  refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R hFxP
      (count := 4) (g := gC3) (by norm_num) (by norm_num) (by norm_num) errG_c3
      l0Plan p p' [] vp.1 st hsteps RProg.w1a_l0_deg.1 (by simp [RProg.w1a_l0_deg.2]) hs).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hri, hRq⟩ ↦
      ⟨by rw [hv, FXT_nil, List.nil_append, FPT_full _ _ _ _ _ hshape.1 hvp, one_mul], hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r1 ↦ ?_
  by_cases hr1 : r1.1.length = 8 ∧ StShape spR0 spV0 p' r1.2.2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr1 ⟨hd.1.trans RProg.w1a_l0_deg.2, hd.2.1⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((vacRoundsSpec (T := 0) hst hcard
      (fun q ↦ r1.2.1 = FXT (Tq q) 18 claim.weights vp.2 1 r1.1 ∧
        RInv Ti pw acc contRows stk p' r1.2.2 q ∧ R q)
      (count := 4) (g := gC3) (by norm_num) zero_le 3 r1.2.1).mono
    (fun _ hd ↦ by simpa using hd.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r2 ↦ ?_
  by_cases hr2 : r2 = (List.replicate 3 0, r1.2.1)
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr2 hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have h11 : (r1.1 ++ r2.1).length = 11 := by rw [hr2]; simp [hr1.1]
  refine ((tailSpecT (T := 0) hst hcard (fun q ↦ RInv Ti pw acc contRows stk p' r1.2.2 q ∧ R q)
      Tq 18 claim hshape vp.2 hvp (r1.1 ++ r2.1, r2.2) h11 errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hri, hRq⟩ ↦ by
      have hvac := PlainFamilyF.vacuous_replicate hFxP q 3 r1.1 (by omega)
        (fun b hb hbN ↦ FXT_vac_family Tq 18 claim.weights hlow vp.2 1 q b (by simp; omega) hbN)
      dsimp only at hv
      rw [hr2] at hv
      dsimp only at hv
      rw [hvac, FXT_full _ _ _ _ _ _ (by simp [hr1.1])]
      exact ⟨hv, hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c' ↦ ?_
  exact (Spec.ret (c', r1.2.2)).mono (fun _ hd ↦ ⟨hd.1, hr1.2, hd.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- Soundness of `layerHRH1` (`L ∈ 1..23` with `zPlan L`, `sPlan L`, and `layerTailH`). -/
noncomputable def layerHRH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (R : β → Prop) (Tq : β → States1) (L : ℕ) (hL : L ∈ List.range' 1 23)
    (claim : KClaim E2) (hshape : ClaimShapeT 18 claim)
    {spR0 spV0 : List E2} (p p' : RProg) (st : RSt1)
    (hsteps : p.afterLayer L = some p') (hs : StShape spR0 spV0 p st) :
    Spec (layerHRH1 Ti pw acc contRows L claim st)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) L) 18 claim ∧
        RInv Ti pw acc contRows stk p st q ∧ R q))
      (fun r h ↦ ClaimShapeT 18 r.1 ∧ StShape spR0 spV0 p' r.2 ∧
        Doomed C (fun q ↦ ClaimTrueT (Tq q) 18 r.1 ∧
          RInv Ti pw acc contRows stk p' r.2 q ∧ R q) h) εS 0 0 := by
  have hL0 : L ≠ 0 := by have := List.mem_range'_1.mp hL; omega
  have hdeg := RProg.w1a_layers_deg L hL
  unfold RProg.afterLayer at hsteps
  rw [ite_eq_right hL0] at hsteps
  rcases h1 : p.steps (zPlan L) with _ | pm
  · rw [h1] at hsteps; simp at hsteps
  rw [h1, Option.bind_some] at hsteps
  unfold layerHRH1
  refine ((packGNSpec (T := 0) hst hcard (fun q ↦ RInv Ti pw acc contRows stk p st q ∧ R q)
      (EqFamilyF.mono (FPT_eqFamily 18 claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaST L claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hri, hRq⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) L 18 claim hshape.1 hv, hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 18
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hshape.1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R
      (FXT_plainFamily 18 claim.weights Tq vp.2 1) (count := 4) (g := gC3) (by norm_num)
      (by norm_num) (by norm_num) errG_c3 (zPlan L) p pm [] vp.1 st h1 hdeg.1
      (by simp [hdeg.2.1]) hs).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hri, hRq⟩ ↦
      ⟨by rw [hv, FXT_nil, List.nil_append, FPT_full _ _ _ _ _ hshape.1 hvp, one_mul], hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rz ↦ ?_
  by_cases hrz : rz.1.length = 6 ∧ StShape spR0 spV0 pm rz.2.2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hrz ⟨hd.1.trans hdeg.2.1, hd.2.1⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((runSegs_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R
      (slot_plainFamily (fun q ↦ coverA (laneXH (Tq q) 18 vp.2 rz.1))
        (fun q ↦ coverB (laneRead (eqKernelAF rz.1) claim.weights) (laneXH (Tq q) 18 vp.2 rz.1) 1))
      (count := 3) (g := gC2) (by norm_num) (by norm_num) (by norm_num) errG_c2
      (sPlan L) pm p' [] rz.2.1 rz.2.2 hsteps hdeg.2.2.1 (by simp [hdeg.2.2.2]) hrz.2).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hv, hri, hRq⟩ ↦
      ⟨by rw [hv, List.nil_append, FXT_six _ _ _ _ hrz.1, slot_nil, cover_sum], hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  by_cases hrs : rs.1.length = 3 ∧ StShape spR0 spV0 p' rs.2.2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hrs ⟨hd.1.trans hdeg.2.2.2, hd.2.1⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((tailSpecH (T := 0) hst hcard (fun q ↦ RInv Ti pw acc contRows stk p' rs.2.2 q ∧ R q)
      Tq 18 claim vp.2 rz.1 hvp hrz.1 (rs.1, rs.2.1) errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hv, hri, hRq⟩ ↦
      ⟨by dsimp only at hv; rw [hv, List.nil_append, slot_full _ _ _ hrs.1], hri, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c' ↦ ?_
  exact (Spec.ret (c', rs.2.2)).mono (fun _ hd ↦ ⟨hd.1, hrs.2, hd.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- Soundness of `layersHRH1` across layers `d, d+1, ..., 23`. -/
noncomputable def layersHRH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (R : β → Prop) (Iq : β → ℕ → KeccakState) {spR0 spV0 : List E2} :
    ∀ (n d : ℕ), 1 ≤ d → d + n = 24 → ∀ (claim : KClaim E2), ClaimShapeT 18 claim →
      ∀ (p p' : RProg) (st : RSt1),
        p.afterLayers (List.range' d n) = some p' → StShape spR0 spV0 p st →
        Spec (layersHRH1 Ti pw acc contRows (List.range' d n) claim st)
          (Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) d) 18 claim ∧
            RInv Ti pw acc contRows stk p st q ∧ R q))
          (fun r h ↦ ClaimShapeT 18 r.1 ∧ StShape spR0 spV0 p' r.2 ∧
            Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 24) 18 r.1 ∧
              RInv Ti pw acc contRows stk p' r.2 q ∧ R q) h) εS 0 0
  | 0, d, _, hd, claim, hshape, p, p', st, hsteps, hs => by
    have hd24 : d = 24 := by omega
    subst hd24
    simp only [List.range'_zero, RProg.afterLayers, Option.some.injEq] at hsteps
    subst hsteps
    exact (Spec.ret (claim, st)).mono (fun _ h ↦ ⟨hshape, hs, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, d, hd1, hd, claim, hshape, p, p', st, hsteps, hs => by
    rw [List.range'_succ] at hsteps ⊢
    simp only [RProg.afterLayers] at hsteps
    rcases h1 : p.afterLayer d with _ | pm
    · rw [h1] at hsteps; simp at hsteps
    rw [h1, Option.bind_some] at hsteps
    have hdMem : d ∈ List.range' 1 23 := List.mem_range'_1.mpr (by omega)
    have hdlt : d < 24 := by omega
    unfold layersHRH1
    refine ((layerHRH1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R
        (fun q ↦ statesOfT (Iq q) (d + 1)) d hdMem claim hshape p pm st h1 hs).mono
      (fun _ hd' ↦ Doomed.mono hd' fun q ⟨hc, hri, hRq⟩ ↦
        ⟨(claimTrueT_round (Iq q) hdlt 18 claim).2 hc, hri, hRq⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
    by_cases hr : ClaimShapeT 18 r.1 ∧ StShape spR0 spV0 pm r.2
    swap
    · exact Spec.dead.mono (fun _ hd' ↦ hr ⟨hd'.1, hd'.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    exact (layersHRH1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk R Iq
      n (d + 1) (by omega) (by omega) r.1 hr.1 pm p' r.2 hsteps hr.2).mono
      (fun _ hd' ↦ hd'.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- Soundness of 4-round no-RMFE `treeEndFrob6 18` into a `BitClaim`. -/
noncomputable def treeEndFrob6_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (stk : β → Stack) (R : β → Prop) (claim : KClaim E2) (hshape : ClaimShapeT 18 claim) :
    Spec (treeEndFrob6 18 claim)
      (Doomed C (fun q ↦ ClaimTrueT (statesOfT (inTree 18 (stk q)) 24) 18 claim ∧ R q))
      (fun en h ↦ Doomed C (fun q ↦
        BitClaim.Holds 22 ⟨en.pt, en.om, en.v⟩ (stk q) ∧ R q) h) εS 0 0 := by
  unfold treeEndFrob6
  refine ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain 17 stk (claim.point.take 17) (claim.point.getD 17 0) claim.weights)
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 4 []
      (treeV' 18 claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hRq⟩ ↦
      ⟨claimTrue_of_treeV' (N := 17) (stk q) claim hshape hv, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  by_cases hlv : lv.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let om := (List.range 64).map fun z ↦
    treeWt (claim.point.getD 17 0) (lv.1.getD 0 0) claim.weights (lv.1.drop 1) z
  refine (Spec.ret (⟨lv.1, claim.point.take 17 ++ lv.1 ++ [0], om, lv.2⟩ : EndFrobOut)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hb, hRq⟩ ↦ ⟨?_, hRq⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hrm : (claim.point.take 17).length = 17 := by simp [hshape.1]
  have hpt22 : (claim.point.take 17 ++ lv.1 ++ [0] : List E2).length = 22 := by
    rw [List.length_append, List.length_append, hrm, hlv]; rfl
  unfold BitClaim.Holds at hb
  dsimp only at hb
  rw [List.nil_append, FeF, cubeSumF_full _ hlv, ← hb]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hom : om.getD z 0 = treeWt (claim.point.getD 17 0) (lv.1.getD 0 0) claim.weights (lv.1.drop 1) z := by
    simp [om, List.getD_eq_getElem?_getD, hz']
  rw [hom, aE_full hlv, bE_full (N := 17) (stk q) hrm hlv]
  refine congrArg (HMul.hMul _) ?_
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt (claim.point.take 17 ++ lv.1 ++ [0]) (boolPt 22 x) *
    bitE (stk q x) z)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [SP.eqPtN hpt22, K.bitE_eq]

/-- Unpacking `stackedClaimsH1` holds into tree, sponge, link, and typed claim obligations. -/
private theorem stackedClaimsH1_unpack (h : Digest) (Ti : Ty.TInst6) (hTi : Ti.Ok)
    (hmaps : Ti.MapsFit Ty.L6) (pw : ℕ → Lvm.FK)
    {δ : List K} {ρ dd : List E2} {u : E2} {o : List E2} {st : RSt1}
    {spR0 spV0 : List E2} (hρ : ρ.length = 17) (hs : StShape spR0 spV0 RProg.final st) {q : Stack}
    (hH : ∀ c ∈ stackedClaimsH1 h Ti δ ρ dd u o st, c.Holds 22 q) :
    WireOk 18 q δ ρ dd ∧ RootOk 18 q h ∧
      stepMleK 20 (st.spR ++ st.spOmPt) (SP.spOf q) = st.spCout ∧
      (∀ l < 25, stepMleK 12 st.spR (SP.yOf q l) = st.spV.getD l 0) ∧
      KsClaimsE2 12 10 (SP.spOf q) (fun x l ↦ SP.yOf q l x) (SP.mOf q) (SP.xOf q)
        (st.kchal.drop 12) st.lkPt st.lkVals ∧
      Ty.RegsE Ti Ty.L6 pw st.ry st.rv (Ty.toPair q) := by
  have hTreeC : ∀ c ∈ K.treeCols 18 h ⟨δ, ρ, dd, u, o, ⟨[], ⟨0, [], [], []⟩⟩, ⟨[], [], []⟩⟩,
      ColTrue 22 q c := fun c hc ↦ by
    have hc' : ((fun pt ↦ eqPt c.1 pt), c.2) ∈ stackedClaimsH1 h Ti δ ρ dd u o st := by
      simp only [stackedClaimsH1, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map_of_mem hc))
    have hcl : c.1.length = 22 := by
      simp only [K.treeCols, List.mem_append, List.mem_map, List.mem_range] at hc
      rcases hc with (⟨m, -, rfl⟩ | ⟨m, -, rfl⟩) | ⟨m, -, rfl⟩ <;> simp [hρ]
    have hhold := hH _ hc'
    unfold StackClaim6.Holds at hhold
    refine ⟨hcl, ?_⟩
    rw [← hhold, ← hcl]
    exact (K.stepMleK_eq_holds q c).symm
  obtain ⟨hW, hRoot⟩ := K.treeCols_inv (N := 17) hTreeC
  let spHd : K.HeadOut := ⟨st.spSl, st.spCst, st.spCl, st.spOmPt, st.spCout⟩
  let spO : K.SpOut := (st.spR, st.spV, (spHd, ⟨[], [], []⟩))
  let lkO : SP.LinkOut := (st.kchal, (st.lkPt, 0), st.lkVals)
  have hSpC : ∀ c ∈ (SP.spS spO lkO).claims, c.Holds 22 q := fun c hc ↦ by
    apply hH c
    simp only [stackedClaimsH1, List.mem_append]
    exact Or.inl (Or.inr hc)
  have hspR := hs.hspR
  have hspOm := hs.hspOm rfl
  have hlkPt := hs.hlkPt rfl
  have hmem : ∀ c ∈ [SP.cY lkO, SP.cIn lkO, SP.cM lkO, SP.cX lkO], c ∈ (SP.spS spO lkO).claims :=
    fun c hc ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  have hCout : stepMleK 20 (st.spR ++ st.spOmPt) (SP.spOf q) = st.spCout := by
    have h1 := SP.pt_holds (p := st.spR ++ st.spOmPt ++ bitsF 2 2) (by simp [hspR, hspOm])
      (hSpC _ List.mem_cons_self)
    rw [SP.blockN (m := 22) (h := 20) (by simp [hspR, hspOm]) rfl (by norm_num)] at h1
    rw [show (2 : ℕ) ^ 20 * 2 = 2 ^ 21 by norm_num] at h1
    exact h1
  have hTied : ∀ l < 25, stepMleK 12 st.spR (SP.yOf q l) = st.spV.getD l 0 := fun l hl ↦ by
    have h1 := SP.pt_holds (p := st.spR ++ bitsF (736 + l) 10) (by simp [hspR])
      (hSpC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [SP.blockN (m := 22) hspR rfl (by norm_num; omega)] at h1
    exact h1
  have hKs : KsClaimsE2 12 10 (SP.spOf q) (fun x l ↦ SP.yOf q l x) (SP.mOf q) (SP.xOf q)
      (st.kchal.drop 12) st.lkPt st.lkVals := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := SP.sum_holds (range 25) (fun l ↦ eqAtF (st.kchal.drop 12) l)
        (fun l ↦ st.lkPt ++ bitsF (736 + l) 10) (fun l _ ↦ by simp [hlkPt])
        (hSpC (SP.cY lkO) (hmem _ (by simp)))
      rw [← h1]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [SP.blockN (m := 22) hlkPt rfl (by norm_num; omega), SP.stepMleF_eq]; rfl
    · have h1 := SP.sum_holds (range 25) (fun l ↦ eqAtF (st.kchal.drop 12) l)
        (fun l ↦ st.lkPt ++ bitsF (512 + l) 10) (fun l _ ↦ by simp [hlkPt])
        (hSpC (SP.cIn lkO) (hmem _ (by simp)))
      rw [← h1]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [SP.blockN (m := 22) hlkPt rfl (by norm_num; omega), SP.stepMleF_eq]
      refine congrArg (HMul.hMul _) (congrArg (stepMleK 12 st.lkPt) (funext fun x ↦ ?_))
      unfold SP.spOf; exact congrArg q (by ring)
    · have h1 := SP.sum_holds (range 17 ×ˢ range 3072)
        (fun i ↦ eqAtF (st.kchal.drop 12) i.1 * eqAtF st.lkPt i.2)
        (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) (fun i _ ↦ by simp)
        (hSpC (SP.cM lkO) (hmem _ (by simp)))
      rw [← h1, Finset.sum_product, SP.ksSplit_eq]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [SP.stepMleK_bits (by norm_num; omega)]; unfold SP.mOf; ring
    · have h1 := SP.sum_holds (range 17) (fun l ↦ eqAtF (st.kchal.drop 12) l)
        (fun l ↦ st.lkPt.take 10 ++ bitsF (2848 + l) 12) (fun l _ ↦ by simp [hlkPt])
        (hSpC (SP.cX lkO) (hmem _ (by simp)))
      rw [← h1]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [SP.blockN (m := 22) (by simp [hlkPt]) rfl (by norm_num; omega), SP.stepMleF_eq]; rfl
  have hTyC : ∀ c ∈ Ty.claimsOnStack (Ty.typedClaimsE Ti st.ry st.rv), c.Holds 22 q := fun c hc ↦ by
    apply hH c
    simp only [stackedClaimsH1, List.mem_append]
    exact Or.inr hc
  have hRec : ∀ c ∈ (Ty.typedClaimsE Ti st.ry st.rv).1, Lvm6.Mb.ClaimE.Holds Ty.L6.nuRec c (Ty.toPair q).2 :=
    fun c hc ↦ (Ty.holds_rec c q).mp (hTyC _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
  have hMain : ∀ c ∈ (Ty.typedClaimsE Ti st.ry st.rv).2, Lvm6.Mb.ClaimE.Holds Ty.L6.nuMain c (Ty.toPair q).1 :=
    fun c hc ↦ (Ty.holds_main c q).mp (hTyC _ (List.mem_append_right _ hc))
  have hRegs : Ty.RegsE Ti Ty.L6 pw st.ry st.rv (Ty.toPair q) :=
    ⟨((Ty.holds_comE Ti Ty.L6 pw hTi hmaps (Ty.toPair q).1 (Ty.toPair q).2 st.ry _).mp
        (hMain _ List.mem_cons_self)).symm,
     ((Ty.holds_sflatE Ti Ty.L6 pw hTi hmaps (Ty.toPair q).1 (Ty.toPair q).2 st.ry _).mp
        (hRec _ List.mem_cons_self)).symm,
     ((Ty.holds_sigmaE Ti Ty.L6 pw hTi hmaps (Ty.toPair q).1 (Ty.toPair q).2 st.ry _).mp
        (hRec _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm,
     ((Ty.holds_ksE Ti Ty.L6 pw hTi hmaps (Ty.toPair q).1 (Ty.toPair q).2 st.ry _).mp
        (hMain _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm⟩
  exact ⟨hW, hRoot, hCout, hTied, hKs, hRegs⟩

open Classical in
/-- Tail half of `ridePrefixH1_spec` (from `preRidersProg` through `treeEndFrob6`). -/
private noncomputable def rideTailH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (h : Digest) (R : β → Prop)
    (δ : List K) (ρ dd : List E2) (u : E2) (o' lanes : List E2)
    (hρ : ρ.length = 17) (ho' : o'.length = 21) (hl : lanes.length = 5) :
    Spec
      (preRidersProg >>= fun st0 ↦
        let cl0 := firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLow u dd ++ o')
        layer0RH1 Ti pw acc contRows cl0 st0 >>= fun r0 ↦
        layersHRH1 Ti pw acc contRows (List.range' 1 23) r0.1 r0.2 >>= fun r23 ↦
        treeEndFrob6 18 r23.1 >>= fun trEn ↦
        pure (⟨δ, ρ, dd, u, oLow u dd ++ o', r23.2, ⟨trEn.pt, trEn.om, trEn.v⟩, r23.2.spFrob⟩ : RidePreOut))
      (Doomed C (fun q ↦
        ZeroOnF (startDelta4 18 (inTree 18 (stk q)) (u :: ρ) (oLow u dd ++ o')) (lanes.take 2) 2 ∧
        WireOk 18 (stk q) δ ρ dd ∧ RootOk 18 (stk q) h ∧
        V.SGood6At contRows (stk q) ∧ Ty.TGoodE Ti Ty.L6 pw (Ty.toPair (stk q)) ∧
        Ty.AccOkE Ti acc ∧ R q))
      (fun p hist ↦ p.ρ.length = 17 ∧ StShape p.st.spR p.st.spV RProg.final p.st ∧
        Doomed C (fun q ↦ BitClaim.Holds 22 p.trBc (stk q) ∧
          BitClaim.Holds 22 p.spBc (stk q) ∧
          WireOk 18 (stk q) p.δ p.ρ p.dd ∧ RootOk 18 (stk q) h ∧
          stepMleK 20 (p.st.spR ++ p.st.spOmPt) (SP.spOf (stk q)) = p.st.spCout ∧
          (∀ l < 25, stepMleK 12 p.st.spR (SP.yOf (stk q) l) = p.st.spV.getD l 0) ∧
          KsClaimsE2 12 10 (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x) (SP.mOf (stk q)) (SP.xOf (stk q))
            (p.st.kchal.drop 12) p.st.lkPt p.st.lkVals ∧
          Ty.RegsE Ti Ty.L6 pw p.st.ry p.st.rv (Ty.toPair (stk q)) ∧ R q) hist) εS 0 0 := by
  have hProg0 : RProg.init.afterLayers (0 :: List.range' 1 23) = some RProg.final := by
    rw [show (0 :: List.range' 1 23) = List.range 24 from by decide]
    exact RProg.w1a_prog_ok
  simp only [RProg.afterLayers, RProg.afterLayer, ↓reduceIte] at hProg0
  rcases hP0 : RProg.init.steps l0Plan with _ | p0
  · rw [hP0] at hProg0; simp at hProg0
  rw [hP0, Option.bind_some] at hProg0
  have ha : (lanes.take 2).length = 2 := by simp [hl]
  have hi : (u :: ρ).length = 18 := by simp [hρ]
  have ho : (oLow u dd ++ o').length = 25 := by simp [oLow, ho']
  let cl0 := firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLow u dd ++ o')
  have hcl0_sh : ClaimShapeT 18 cl0 := firstClaimT_shape hi
  have hcl0_low : ∀ j, 256 ≤ j → cl0.weights.getD j 0 = 0 := fun j hj ↦ by
    rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj
  let Rmid : β → Prop := fun q ↦
    ClaimTrueT (statesOfT (inTree 18 (stk q)) 0) 18 cl0 ∧
    WireOk 18 (stk q) δ ρ dd ∧ RootOk 18 (stk q) h ∧ R q
  refine ((preRidersProg_spec hst hcard Ti hTi pw acc contRows stk Rmid).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hS, hTg, hAcc, hct, hW, hroot, hRq⟩ ↦
      ⟨zeroOn_of_firstT4 18 (inTree 18 (stk q)) ha ho hct, hW, hroot, hS, hTg, hAcc, hRq⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun st0 ↦ ?_
  by_cases hst0 : StShape st0.spR st0.spV RProg.init st0
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hst0 hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  let Rlay : β → Prop := fun q ↦
    (∀ l < 25, stepMleK 12 st0.spR (SP.yOf (stk q) l) = st0.spV.getD l 0) ∧
    WireOk 18 (stk q) δ ρ dd ∧ RootOk 18 (stk q) h ∧ R q
  refine ((layer0RH1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk Rlay
      (fun q ↦ statesOfT (inTree 18 (stk q)) 1) cl0 hcl0_sh hcl0_low RProg.init p0 st0 hP0 hst0).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hri, htied, hW, hroot, hRq⟩ ↦
      ⟨hri, htied, (claimTrueT_round (inTree 18 (stk q)) (show 0 < 24 by norm_num) 18 cl0).2 hct, hW, hroot, hRq⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r0 ↦ ?_
  by_cases hr0 : ClaimShapeT 18 r0.1 ∧ StShape st0.spR st0.spV p0 r0.2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr0 ⟨hd.1, hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  refine ((layersHRH1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk Rlay
      (fun q ↦ inTree 18 (stk q)) 23 1 (by norm_num) (by norm_num) r0.1 hr0.1 p0 RProg.final r0.2 hProg0 hr0.2).mono
    (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r23 ↦ ?_
  by_cases hr23 : ClaimShapeT 18 r23.1 ∧ StShape st0.spR st0.spV RProg.final r23.2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr23 ⟨hd.1, hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  refine ((treeEndFrob6_spec hst hcard stk
      (fun q ↦ RInv Ti pw acc contRows stk RProg.final r23.2 q ∧ Rlay q) r23.1 hr23.1).mono
    (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun trEn ↦ ?_
  have hsFin : StShape r23.2.spR r23.2.spV RProg.final r23.2 := by
    have h1 := hr23.2
    rw [← h1.hspR_eq, ← h1.hspV_eq] at h1
    exact h1
  refine (Spec.ret (⟨δ, ρ, dd, u, oLow u dd ++ o', r23.2, ⟨trEn.pt, trEn.om, trEn.v⟩, r23.2.spFrob⟩ : RidePreOut)).mono
    (fun _ hd ↦ ⟨hρ, hsFin, Doomed.mono hd fun q ⟨hTrB, hSpB, hW, hRoot, hCout, hTied, hKs, hRegs, hRq⟩ ↦ ?_⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  refine ⟨hTrB, ⟨?_, ?_, ?_, ?_⟩, ?_, hW, hRoot, hRq⟩
  · simp only [SpOutInv, RProg.final, show (8 : ℕ) ≠ 0 by omega, show ¬ (8 : ℕ) < 8 by omega, ↓reduceIte]
    exact hCout
  · simp only [SpChainInv, RProg.final, show ¬ (26 : ℕ) < 26 by omega, show ¬ (8 : ℕ) < 8 by omega, ↓reduceIte]
    exact hSpB
  · simp only [LinkInv, RProg.final, show (12 : ℕ) ≠ 0 by omega, show ¬ (12 : ℕ) < 12 by omega, ↓reduceIte]
    exact hKs
  · simp only [TypedInv, RProg.final, show ¬ (20 : ℕ) < 20 by omega, show ¬ (21 : ℕ) < 21 by omega, ↓reduceIte]
    exact hRegs
  · rw [← hr23.2.hspR_eq, ← hr23.2.hspV_eq]; exact hTied

open Classical in
/-- Soundness of `ridePrefixH1` on finite subsingleton candidate sets. -/
noncomputable def ridePrefixH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (Ti : Ty.TInst6) (hTi : Ti.Ok) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (haccLen : acc.1.length = Ty.phiVarsE)
    (contRows : List ℕ) (hnd : contRows.Nodup) (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (h : Digest) (R : β → Prop) :
    Spec (ridePrefixH1 Ti pw acc contRows)
      (Doomed C (fun q ↦ TreeOkG 18 (stk q) h ∧ V.SGood6At contRows (stk q) ∧
        Ty.TGoodE Ti Ty.L6 pw (Ty.toPair (stk q)) ∧ Ty.AccOkE Ti acc ∧ R q))
      (fun p hist ↦ p.ρ.length = 17 ∧ StShape p.st.spR p.st.spV RProg.final p.st ∧
        Doomed C (fun q ↦ BitClaim.Holds 22 p.trBc (stk q) ∧
          BitClaim.Holds 22 p.spBc (stk q) ∧
          WireOk 18 (stk q) p.δ p.ρ p.dd ∧ RootOk 18 (stk q) h ∧
          stepMleK 20 (p.st.spR ++ p.st.spOmPt) (SP.spOf (stk q)) = p.st.spCout ∧
          (∀ l < 25, stepMleK 12 p.st.spR (SP.yOf (stk q) l) = p.st.spV.getD l 0) ∧
          KsClaimsE2 12 10 (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x) (SP.mOf (stk q)) (SP.xOf (stk q))
            (p.st.kchal.drop 12) p.st.lkPt p.st.lkVals ∧
          Ty.RegsE Ti Ty.L6 pw p.st.ry p.st.rv (Ty.toPair (stk q)) ∧ R q) hist) εS 0 0 :=
  let Rpre : β → Prop := fun q ↦ V.SGood6At contRows (stk q) ∧
    Ty.TGoodE Ti Ty.L6 pw (Ty.toPair (stk q)) ∧ Ty.AccOkE Ti acc ∧ R q
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG 18 (stk q) h ∧ Rpre q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) 16
      (AliveR 18 stk h Rpre δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := 17) stk h Rpre δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = 17 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR 18 stk h Rpre δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR 18 stk h Rpre δ ρ q)
      (fun u q ↦ AliveU 18 stk h Rpre δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := 17) (by norm_num) stk h Rpre δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU 18 stk h Rpre δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  let Rtr : β → Prop := fun q ↦ WireOk 18 (stk q) δ ρ dd ∧ RootOk 18 (stk q) h ∧ Rpre q
  let δTr : β → ℕ → E2 := fun q ↦ startDelta4 18 (inTree 18 (stk q)) (u :: ρ) (oLow u dd ++ o')
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveTakeF δTr Rtr 2) (errG 0 1)
      (fun acc q hq ↦ zeroAliveTakeG_escape (g := 0) (by norm_num) δTr Rtr 2 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hW, hroot, hRp⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := claims_of_zeroOn4 18 (inTree 18 (stk q)) (u :: ρ) (oLow u dd ++ o') hz m hm
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hRp⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
  (rideTailH1_spec hst hcard Ti hTi pw acc haccLen contRows hnd hrows stk h R
      δ ρ dd u o' lanes hρ ho' hl).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hW, hroot, hRp⟩ ↦
      ⟨by simp [hl], hz, hW, hroot, hRp⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ ho' hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hdd hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hρ (hd.1.trans (by norm_num))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hδ hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

open Classical in
/-- Soundness of `rideBodyH1` on finite subsingleton candidate sets (`εS = εI`). -/
noncomputable def rideBodyH1_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (inst : Ty.TyInst6) (contRows : List ℕ) (hnd : contRows.Nodup)
    (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12)
    (stk : β → Stack) (h : Digest) (R : β → Prop) :
    Spec (rideBodyH1 inst.Ti inst.pw inst.acc contRows h)
      (Doomed C (fun q ↦ (TreeOkAt 17 (stk q) h ∧ V.SGood6At contRows (stk q) ∧
        Ty.TGood6 inst (stk q)) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ (out.1.Holds 22 (stk q) ∧
        (∀ c ∈ out.2, c.Holds 22 (stk q))) ∧ R q) hist) εS 0 0 := by
  unfold rideBodyH1
  refine ((ridePrefixH1_spec hst hcard inst.Ti inst.ok inst.pw inst.acc inst.accLen
      contRows hnd hrows stk h R).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hTr, hSp, hTg, hAcc, hRq⟩ ↦
      ⟨⟨treeOkG_treeOkAt 17 (stk q) h hTr, hSp, ⟨hTg, hAcc⟩⟩, hRq⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  by_cases hp : p.ρ.length = 17 ∧ StShape p.st.spR p.st.spV RProg.final p.st
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp ⟨hd.1, hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  let Rrest : β → Prop := fun q ↦
    WireOk 18 (stk q) p.δ p.ρ p.dd ∧ RootOk 18 (stk q) h ∧
    stepMleK 20 (p.st.spR ++ p.st.spOmPt) (SP.spOf (stk q)) = p.st.spCout ∧
    (∀ l < 25, stepMleK 12 p.st.spR (SP.yOf (stk q) l) = p.st.spV.getD l 0) ∧
    KsClaimsE2 12 10 (SP.spOf (stk q)) (fun x l ↦ SP.yOf (stk q) l x) (SP.mOf (stk q)) (SP.xOf (stk q))
      (p.st.kchal.drop 12) p.st.lkPt p.st.lkVals ∧
    Ty.RegsE inst.Ti Ty.L6 inst.pw p.st.ry p.st.rv (Ty.toPair (stk q)) ∧ R q
  refine ((frobEnd6Spec 22 hst hcard stk Rrest p.trBc p.spBc).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨⟨h1, h2⟩, hr⟩ ↦ ⟨h1, h2, hr⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun fr ↦ ?_
  refine (Spec.ret (fr.2.2, stackedClaimsH1 h inst.Ti p.δ p.ρ p.dd p.u p.o p.st)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨⟨hFcl, hSt⟩, hRq⟩ ↦ ?_) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  obtain ⟨hW, hRoot, hCout, hTied, hKs, hRegs⟩ :=
    stackedClaimsH1_unpack h inst.Ti inst.ok inst.maps inst.pw hp.1 hp.2 hSt
  exact ⟨hFcl, hW, hRoot, hCout, hTied, hKs, hRegs, hRq⟩

/-- **`rideBodyH1` in `DoomSpec` form**: transfers doom of `TreeOkAt 17 ∧ SGood6At ∧ TGood6`
to doom of `fcl.Holds 22 ∧ ∀ c ∈ st, c.Holds 22` at `εI` (lead `0`, no commitment). -/
theorem rideBodyH1_doom (inst : Ty.TyInst6) (contRows : List ℕ) (hnd : contRows.Nodup)
    (hrows : ∀ i ∈ contRows, 1 ≤ i ∧ i < 2 ^ 12) (h : Digest) :
    DoomSpec (rideBodyH1 inst.Ti inst.pw inst.acc contRows h)
      (fun q ↦ TreeOkAt 17 q h ∧ V.SGood6At contRows q ∧ Ty.TGood6 inst q)
      (fun out q ↦ out.1.Holds 22 q ∧ ∀ c ∈ out.2, c.Holds 22 q) :=
  doomSpec_of fun _ hst hcard stk R ↦ ⟨rideBodyH1_spec hst hcard inst contRows hnd hrows stk h R⟩

end TopSpec

end Lvm6.RideH1
