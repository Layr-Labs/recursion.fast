-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Tree
import Lvm6TyStmt
import Lvm6AsmRing

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V R9T24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

theorem cMF24_dec (lk : LkF) :
    (cMF24 lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0)).dec =
      SP.cMP Node.R14.placement24 (lkD lk) := by
  simp only [FClaim.dec, cMF24]
  refine Prod.ext (funext fun x ↦ ?_) (toE2_getD _ _)
  dsimp only
  have hw (pt : List E2) : (SP.cMP Node.R14.placement24 (lkD lk)).1 pt =
      eqAtF ((pt.take 24).drop 18) 14 *
        C44.cmTab (lkD lk).2.1.1 ((lkD lk).1.drop 13) ((pt.take 24).take 18) 7168 17 0 := by
    have ha : Node.R14.placement24.recOff = 2 ^ 18 * 14 := by
      change 14 * 2 ^ 18 = 2 ^ 18 * 14
      exact Nat.mul_comm _ _
    have hm : Node.R14.placement24.M = 24 := rfl
    have hsplit : Node.R14.placement24.split = 7168 := rfl
    simp only [SP.cMP, ha, hm, hsplit]
    exact C44.cMW_eqW 24 18 14 7168 (by decide) _ _ _
  rw [hw, toE2_mul', toE2_eqAtF, cmTabF_spec _ _ _ _ _ _ (by norm_num)]
  simp only [recSlot24, List.map_drop, List.map_take, map_toE2_ofE2, lkD, scD]

theorem spSF24_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) :
    PhF.dec (spSF24 o lk) = SP.spSP Node.R14.placement24 (spD o) (lkD lk) := by
  have hSel : Node.R14.placement24.spSel = 6 := by decide
  have hSelBits : Node.R14.placement24.spSelBits = 5 := rfl
  have hY : Node.R14.placement24.yIdx = 15 * 32 := by decide
  have hSp : Node.R14.placement24.spIdx = 6 * 64 := by decide
  have hx : Node.R14.placement24.xIdx = 17 * 2 ^ 8 := by decide
  have hyBits : Node.R14.placement24.M - Node.R14.placement24.yLog = 11 := rfl
  have hxBits : Node.R14.placement24.M - Node.R14.placement24.xLog = 14 := rfl
  have hxLog : Node.R14.placement24.xLog = 10 := rfl
  have hM : Node.R14.placement24.M = 24 := rfl
  have hTied (l : ℕ) : SP.cTiedP Node.R14.placement24 (spD o) l =
      (fun q ↦ eqPt (o.1.map FE2.toE2 ++ bitsF (15 * 32 + l) 11) q,
        (o.2.1.map FE2.toE2).getD l 0) := by
    simp only [SP.cTiedP, spD, hY, hyBits]
  simp only [PhF.dec, spSF24, SP.spSP, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, pcF_dec, pcDec, laneSF_dec, cMF24_dec,
    SP.cOutP, SP.cYP, SP.cInP, SP.cXP, hTied, spD, coreD, lkD, scD,
    HeadOutF.dec, EndOutF.dec, List.map_drop, List.map_take, ← coe_tE, map_bitsF tE, map_getD, hSel, hSelBits, hY, hSp, hx, hyBits, hxLog, hM]
  rfl

end Lvm6.V.T24

namespace Lvm6.V.T24N
open LeanVM.Protocol.Compile Lvm.Replay T24

/-- The executable sponge phase uses the same continuation rows and stack claims as the logical phase. -/
def spongePhase24 (sh : Lvm6.Shape) : VerifierProgram Lvm6.TreeOut :=
  if SP.SpShapeOK sh then SP.spongeBodyP Node.R14.placement24 else VerifierProgram.fail

theorem tw_spongePhase24N (sh : Lvm6.Shape) : TwinF PhF.dec (spongePhase24 sh) (fSpongePhase24N sh) := by
  unfold spongePhase24 fSpongePhase24N SP.spongeBodyP
  rw [Node.R14.contRowsP24_eq]
  by_cases h : SP.SpShapeOK sh
  · simp only [h, ite_true, decide_true]
    exact tw_bind (tw_spCaller6 13) fun o ↦ tw_bind (tw_ksLink 13 10 (contRowsOf bT24)) fun lk ↦
      tw_pure (spSF24_dec o lk)
  · simp only [h, ite_false, decide_false]
    intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V.T24N

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Lvm6.V.T24N

open RecursionFast Lvm Lvm.E2V Lvm.Replay Lvm.FS LeanVM.Parameters LeanVM.Protocol.Ring
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Verifier
open Lvm6.Ty Lvm6.QD Lvm6.V.T24 Lvm6.Node.R14

/-- The recursive claims lifted from the T24 stream column, with the parent typed-program output. -/
noncomputable def typedPhase24 (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    VerifierProgram (List StackClaim6) :=
  if sh.M = L6.nuMain then
    typedProgE Ti L6 pw acc >>= fun out ↦ pure (out.1.map (recClaimG 18 T24.recOff24) ++ out.2)
  else VerifierProgram.fail

theorem recClaimF24_dec (c : FClaim) : (T24.recClaimF24 c).dec = recClaimG 18 T24.recOff24 c.dec := by
  simp only [FClaim.dec, T24.recClaimF24, recClaimG, Prod.mk.injEq, and_true]
  funext X
  rw [toE2_mul', toE2_eqAboveF, map_toE2_ofE2, List.map_take]

theorem tw_typedPhase24 (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2)
    (hok : Ti.Ok) (hlay : TyLayOk Ti) (hreg : regsOkB Ti = true) {tab : List FE2 → FE2}
    (htab : PhiOk tab Ti.Q Ti.lay) :
    TwinF (List.map FClaim.dec) (typedPhase24 sh Ti pw acc) (fTypedPhase24 sh Ti pw acc tab) := by
  unfold typedPhase24 fTypedPhase24
  split_ifs
  · have hex : fTypedProgEX Ti L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2) =
        fTypedProgE Ti L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2) := by
      unfold fTypedProgEX fTypedProgE
      rw [typedClaimsFX_eq Ti hreg]
    rw [hex]
    have h := tw_typedProgE hok hlay L6 pw htab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2)
    rw [map_toE2_ofE2, FE2.toE2_ofE2] at h
    refine tw_bind h fun out ↦ tw_pure ?_
    simp only [List.map_append, List.map_map, Function.comp_def, recClaimF24_dec, tcD]
  · exact tw_fail _

noncomputable def claimOf24 (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  Ring.batch o.2 (placeRingOf 12 (ringOf (sl.getD 0 ⟨[], 0⟩) o.1.1.1 o.1.1.2)
    (ringOf (sl.getD 1 ⟨[], 0⟩) o.1.2.1 o.1.2.2) st)

noncomputable def ringPhase24 (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOK sh sl) >>= fun _ ↦ e2Sep >>= fun _ ↦
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenges 33 >>= fun cs ↦
  VerifierProgram.require (powOK sh.gRing (cs.headD 0)) >>= fun _ ↦ pure (claimOf24 sl st (ringOut6 cs))

theorem claimOf24F_dec (sl : List SliceF) (st : List FClaim) (as : List Digest) :
    (claimOf24F sl st (ringOut6F as)).dec =
      claimOf24 (sl.map SliceF.dec) (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOf24F, claimOf24, batchF_dec, placeRingF24, placeRingOf, ringOfF_dec, sl_getD,
    ringOut6F, ringOut6, decAns, map_fe2OfAns, List.map_take, List.map_drop, List.map_append, List.map_cons]

theorem tw_ringPhase24 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ringPhase24 sh (sl.map SliceF.dec) (st.map FClaim.dec)) (fRingPhase24 sh sl st) := by
  unfold ringPhase24
  refine tw_guard _ _ ?_ ?_
  · simp only [ringOK, decide_eq_true_iff, List.forall_mem_map, SliceF.dec, List.length_map]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ ↦ ?_
  refine tw_skipRead ?_
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr ↦ ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff _ as) (tw_pure (claimOf24F_dec sl st as)) π tr

theorem ringPhase24_follows (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    Follows (ringPhase24 sh sl st) (opsOf sh.levs sh.ringPart) := by
  rw [ringOps]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 33) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl


end Lvm6.V.T24N

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm6.Ty

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.Mb
open scoped ENNReal

def claimsOnStackAt (slot : ℕ) (out : OpenClaimsE) : List StackClaim6 :=
  out.1.map (recClaimG 18 (slot * 2 ^ 18)) ++ out.2

noncomputable def typedPhaseAt (slot : ℕ) (sh : Shape) (i : TyInst6) : VerifierProgram (List StackClaim6) :=
  if sh.M = L6.nuMain then typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out)
  else VerifierProgram.fail

def TGoodAt (slot : ℕ) (i : TyInst6) (q : Stack) : Prop :=
  TGoodE i.Ti L6 i.hτ i.pw (toPairG 24 18 (slot * 2 ^ 18) q) ∧ AccOkE i.Ti i.acc

private noncomputable def typedSpecOneAt (slot : ℕ) (hslot : slot < 2 ^ (24 - 18))
    (i : TyInst6) (R : Stack → Prop) (S : Set Stack) (hS : S.Subsingleton) :
    Spec (typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out))
      (fun h ↦ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
      εI 0 0 := by
  classical
  let pair := toPairG 24 18 (slot * 2 ^ 18)
  let S' : Set (Column L6.nuMain × Column L6.nuRec) := pair '' S
  let R' : Column L6.nuMain × Column L6.nuRec → Prop := fun p ↦ ∃ q ∈ S, pair q = p ∧ R q
  have hfin : S'.Finite := (hS.image pair).finite
  have hcard : S'.ncard ≤ 1 := (Set.ncard_le_one_iff_subsingleton).mpr (hS.image pair)
  let f : List Ev → List Ev := fun h ↦ Ev.commit 0 0 default :: h
  have hspec := Classical.choice (typedSpecE i.Ti L6 i.pw i.acc i.hτ (fun _ ↦ S') R' (L₀ := 1)
    (εmax := εI) (T := 0) (fun _ ↦ True) i.ok i.maps rfl i.accLen i.sc i.lay i.keys i.fix i.lin i.μBus
    (fun _ _ _ ↦ rfl) (fun _ ↦ hfin) (fun _ ↦ hcard) εI_lt_one errsE_at)
  refine (Spec.shiftNQ (nq_typedProgE _ _ _ _) f hspec
    (Pre' := fun h ↦ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
    (Post' := fun out h ↦ Doomed (fun _ ↦ S') (fun p ↦ TClaimsHoldE L6 out p ∧ R' p) h) ?_ ?_).bind'
    fun out ↦ ?_
  · intro h hd
    refine ⟨trivial, ⟨default, rfl⟩, fun p hp hA ↦ ?_⟩
    obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
    obtain ⟨q, hqS, rfl⟩ := hp
    have hq' : TGoodE i.Ti L6 i.hτ i.pw (pair q') := by rw [hq'p]; exact hA.1
    exact hd q' hq'S ⟨⟨hq', hA.2.2⟩, hRq'⟩
  · exact fun _ _ _ hp ↦ hp
  · refine (Spec.ret (Post := fun out h ↦ Doomed (fun _ ↦ S)
        (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
      (claimsOnStackAt slot out)).mono (fun _ hD q hqS hq ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    refine hD (pair q) ⟨q, hqS, rfl⟩ ⟨⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, q, hqS, rfl, hq.2⟩
    · exact (holds_recG 24 18 slot (by decide) hslot c q).mp (hq.1 _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
    · exact (holds_mainG 24 18 (slot * 2 ^ 18) c q).mp (hq.1 _ (List.mem_append_right _ hc))

theorem typedSpecAt (slot : ℕ) (hslot : slot < 2 ^ (24 - 18)) :
    Stmt.typedSpecE (typedPhaseAt slot) (TGoodAt slot) := by
  classical
  intro sh i C R G hCG hsub
  unfold typedPhaseAt
  split_ifs with hM
  · rw [hM]
    let F : ∀ S : Set Stack, Spec (typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out))
        (fun h ↦ S.Subsingleton ∧ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
        (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
        εI 0 0 :=
      fun S ↦ if hS : S.Subsingleton then (typedSpecOneAt slot hslot i R S hS).mono
        (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
      else specOfFalseG fun _ hp ↦ hS hp.1
    exact ⟨((Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hp.2⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)⟩
  · exact ⟨Spec.fail⟩

theorem typedSpec24 : Stmt.typedSpecE (fun sh i ↦ V.T24N.typedPhase24 sh i.Ti i.pw i.acc) (TGoodAt 14) :=
  typedSpecAt 14 (by decide)

end Lvm6.Ty

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 250000

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm Lvm.E2V Finset
open Lvm.ASM (εS)
open Lvm6.Node.R14 (placement24)
open scoped ENNReal

def spOf24 (q : Stack) (x : ℕ) : K := q (x + 6 * 2 ^ 19)

def yOf24 (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 13 * (15 * 32 + l))

def mOf24 (q : Stack) (x l : ℕ) : K := q (17 * x + l + 14 * 2 ^ 18)

def xOf24 (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (17 * 2 ^ 8 + l))

def LinkRel24 (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 13 (contRowsP placement24) (spOf24 q) (fun i l ↦ yOf24 q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 13 10) (mOf24 q) (xOf24 q))

def SGood24 (q : Stack) : Prop :=
  RegionValid 13 (spOf24 q) ∧ Lvm.KG.OutRel 13 25 (spOf24 q) (yOf24 q) ∧ LinkRel24 q

theorem contRows24_bounds : ∀ i ∈ contRowsP placement24, 1 ≤ i ∧ i < 2 ^ 13 :=
  contRowsP_bounds placement24 (by decide) (by decide) (by decide)

theorem contRows24_nodup : (contRowsP placement24).Nodup :=
  contRowsP_nodup placement24 (by decide) (by decide)

end Lvm6.SP

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 250000

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm Lvm.E2V Finset
open Lvm.ASM (εS)
open Lvm6.Node.R14 (placement24)
open scoped ENNReal

theorem claimsOfHolds24 {o : K.SpOut} (hs : K.SpongeShape 13 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 13) {q : Stack} (hH : (spSP placement24 o lk).Holds 24 q) :
    KsClaimsE2 13 10 (spOf24 q) (fun x l ↦ yOf24 q l x) (mOf24 q) (xOf24 q) (lk.1.drop 13) lk.2.1.1
        lk.2.2 ∧ K.SpongeClaims 13 25 (spOf24 q) (yOf24 q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spSP placement24 o lk).claims, c.Holds 24 q := hH.2
  have hmem : ∀ c ∈ [cYP placement24 lk, cInP placement24 lk, cMP placement24 lk, cXP placement24 lk], c ∈ (spSP placement24 o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (15 * 32 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cYP placement24 lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (6 * 64 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cInP placement24 lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOf24
    congr 1
    ring
  · have hc := hC (cMP placement24 lk) (hmem _ (by simp))
    have hm : cMP placement24 lk =
        ((fun pt ↦ ∑ i ∈ range 17 ×ˢ range 7168,
          eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2 *
            eqPt (bitsF (17 * i.2 + i.1 + 14 * 2 ^ 18) 24) pt), lk.2.2.getD 2 0) := rfl
    rw [hm] at hc
    have h := sum_holds (range 17 ×ˢ range 7168)
      (fun i ↦ eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 14 * 2 ^ 18) 24) (fun i _ ↦ by simp) hc
    rw [← h, Finset.sum_product, ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [stepMleK_bits (by norm_num; omega)]
    unfold mOf24
    ring
  · have hc := hC (cXP placement24 lk) (hmem _ (by simp))
    have hm : cXP placement24 lk =
        ((fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 13) l *
          eqPt (lk.2.1.1.take 10 ++ bitsF (17 * 2 ^ 8 + l) 14) pt), lk.2.2.getD 3 0) := rfl
    rw [hm] at hc
    have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (17 * 2 ^ 8 + l) 14) (fun l _ ↦ by simp [hρ]) hc
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have hc := hC (cOutP placement24 o) List.mem_cons_self
    have hm : cOutP placement24 o =
        (fun q ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5) q, o.2.2.1.cout) := rfl
    rw [hm] at hc
    have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5) (by simp [hr, hϱ]) hc
    rw [blockN (m := 24) (h := 19) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    change (∑ x : Fin (2 ^ 24), eqPt (o.2.2.2.pt ++ bitsF 6 5) (boolPt 24 x) * bitE (q x) i) =
      o.2.2.2.s.getD i 0 at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 6 5) (boolPt 24 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 6 5 : List E2).length = 24 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 6 < 2 ^ 5) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; rfl
  · have hc := hC (cTiedP placement24 o l) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)))
    have hm : cTiedP placement24 o l =
        (fun q ↦ eqPt (o.1 ++ bitsF (15 * 32 + l) 11) q, o.2.1.getD l 0) := rfl
    rw [hm] at hc
    have h := pt_holds (p := o.1 ++ bitsF (15 * 32 + l) 11) (by simp [hr]) hc
    rw [blockN (m := 24) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: K1's caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def spongeBodySpec24 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec (spongeBodyP placement24) (Doomed C (fun q ↦ SGood24 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist) εS 0 0 :=
  ((K.spongeSpec6 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf24 (stk q))
      (fun q ↦ yOf24 (stk q)) (fun q ↦ LinkRel24 (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : K.SpongeShape 13 o then
    ((ksLinkSpecE2 hst hcard 13 10 (by norm_num) (contRowsP placement24) contRows24_nodup contRows24_bounds
        (fun q ↦ spOf24 (stk q)) (fun q x l ↦ yOf24 (stk q) l x) (fun q ↦ mOf24 (stk q))
        (fun q ↦ xOf24 (stk q)) (fun q ↦ K.SpongeClaims 13 25 (spOf24 (stk q)) (yOf24 (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist)
        (spSP placement24 o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claimsOfHolds24 hs hd.1 hH).1, (claimsOfHolds24 hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **ASM's sponge obligation**: `Stmt.spongeSpec6 (fun sh _ ↦ V.T24N.spongePhase24 sh)` with the relation `SGood24`. -/
theorem spongeSpec24 : Stmt.spongeSpec6 (fun sh _ ↦ V.T24N.spongePhase24 sh) (fun _ q ↦ SGood24 q) := by
  intro sh x
  simp only [V.T24N.spongePhase24]
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨spongeBodySpec24 hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.SP

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open Lvm6.Node.R14 (placeRingOf)
open scoped ENNReal

/-- The parent ring phase with the second ring claim inserted after the indicated tree columns. -/
noncomputable def claimOfAt (n : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  Ring.batch o.2 (placeRingOf n (ringOf (sl.getD 0 ⟨[], 0⟩) o.1.1.1 o.1.1.2)
    (ringOf (sl.getD 1 ⟨[], 0⟩) o.1.2.1 o.1.2.2) st)

noncomputable def ringBodyAt (n g : ℕ) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOK g (cs.headD 0)) >>= fun _ ↦ pure (claimOfAt n sl st (ringOut6 cs))

noncomputable def ringPhaseAt (n : ℕ) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOK sh sl) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyAt n sh.gRing sl st

private theorem mem_placeRingAt (n : ℕ) {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ placeRingOf n rt rs st) : x = rt ∨ x = rs ∨ x ∈ st := by
  simp only [placeRingOf, List.mem_append, List.mem_cons] at hx
  rcases hx with ((h | h | h) | h | h)
  · exact Or.inr (Or.inr (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_of_mem_drop h))

private theorem placeRing_memAt (n : ℕ) {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ st) : x ∈ placeRingOf n rt rs st := by
  have e : st = st.take 1 ++ ((st.drop 1).take n ++ st.drop (n + 1)) := by
    rw [show st.drop (n + 1) = (st.drop 1).drop n by rw [List.drop_drop, Nat.add_comm], List.take_append_drop,
      List.take_append_drop]
  rw [e] at hx
  simp only [placeRingOf, List.mem_append, List.mem_cons] at hx ⊢
  tauto

private theorem rt_mem_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    rt ∈ placeRingOf n rt rs st := by
  simp [placeRingOf]

private theorem rs_mem_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    rs ∈ placeRingOf n rt rs st := by
  simp [placeRingOf]

private theorem length_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRingOf n rt rs st).length = st.length + 2 := by
  simp only [placeRingOf, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

private theorem card_badRingAt_le (n M : ℕ) (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hlen : ∀ c ∈ sl, c.pt.length = M) (q : Stack)
    (h : ¬ ((∀ c ∈ sl, c.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (claimOfAt n sl st (outL y)).Holds M q).card ≤
      (st.length + 3) * (2 ^ 128) ^ 32 := by
  classical
  let s0 : SliceClaim := sl.getD 0 ⟨[], 0⟩
  let s1 : SliceClaim := sl.getD 1 ⟨[], 0⟩
  let D : X6 → List E2 := fun x ↦ (placeRingOf n (ringOf s0 (List.ofFn x.1.1) (List.ofFn x.1.2))
    (ringOf s1 (List.ofFn x.2.1) (List.ofFn x.2.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 2 := fun x ↦ by simp [D, length_placeRingAt]
  have hcard : (univ.filter fun y : X6 × E2 ↦ (claimOfAt n sl st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfAt, outL,
      sdef_batch, D, s0, s1]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      (st.length + 1) + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by
        by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hpair : Fintype.card ((Fin 8 → E2) × (Fin 8 → E2)) = (2 ^ 128) ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  have hZ : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 31 := by
    by_cases hst : ∀ c ∈ st, c.Holds M q
    · have hsl' : ¬ ∀ c ∈ sl, c.Holds M q := fun hs ↦ h ⟨hs, hst⟩
      push_neg at hsl'
      obtain ⟨c, hc, hnc⟩ := hsl'
      rcases mem_two hsl hc with e0 | e1
      · have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf s0 (List.ofFn x.1.1) (List.ofFn x.1.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rt_mem_placeRingAt n _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_fst (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf s0 (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M s0 (by rw [show s0 = c from e0.symm]; exact hlen c hc) q
          (by rw [show s0 = c from e0.symm]; exact hnc)
        calc _ ≤ 2 * (2 ^ 128) ^ 15 * (2 ^ 128) ^ 16 := Nat.mul_le_mul_right _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
      · have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf s1 (List.ofFn x.2.1) (List.ofFn x.2.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRingAt n _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_snd (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf s1 (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M s1 (by rw [show s1 = c from e1.symm]; exact hlen c hc) q
          (by rw [show s1 = c from e1.symm]; exact hnc)
        calc _ ≤ (2 ^ 128) ^ 16 * (2 * (2 ^ 128) ^ 15) := Nat.mul_le_mul_left _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
    · have : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRing_memAt n hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X6 = (2 ^ 128) ^ 32 := by
    rw [Fintype.card_prod, hpair, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X6, ((st.length + 1) + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 32 * (st.length + 1) +
          (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 32 * (st.length + 1) + 2 * (2 ^ 128) ^ 31 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 3) * (2 ^ 128) ^ 32 := by ring

private theorem claimOfAt_mle (n M : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : ∀ c ∈ sl, c.pt.length = M)
    (h2 : sl.length = 2) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (claimOfAt n sl st o) := by
  have h0 : sl.getD 0 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h1 : sl.getD 1 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingAt n hc with rfl | rfl | hc'
  · exact ringOf_mle M _ (hlen _ h0) _ _
  · exact ringOf_mle M _ (hlen _ h1) _ _
  · exact hst c hc'

private theorem ringSpecAtDoom {β : Type} (n : ℕ) [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length ≤ 2) (hJ : st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ringPhaseAt n sh sl st)
      (Doomed C fun q ↦ ((∀ c ∈ sl, c.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧
        R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let A : β → Prop := fun q ↦
    ((∀ c ∈ sl, c.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := grpEpsE L₀ (st.length + 3) sh.gRing
  refine ⟨(Spec.require (c := ringOK sh sl) (Post := fun _ h ↦ Doomed C A h ∧ ringOK sh sl)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ringOK sh sl
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hg, hlen, hsl2⟩ := hok
  have hmle : ∀ o, Claim.Mle sh.M (claimOfAt n sl st o) := fun o ↦
    claimOfAt_mle n sh.M sl st o hlen hsl2 hma
  have heI : e ≤ εI := by
    have h1 : e ≤ errG sh.gRing ((sh.J₀ + 3) * sh.L₀) := by
      show grpEpsE L₀ (st.length + 3) sh.gRing ≤ _
      rw [← errG_grpEpsE]
      unfold errG
      have hc : ((L₀ : ℕ) : ℝ≥0∞) * ((st.length + 3 : ℕ) : ℝ≥0∞) ≤
          (((sh.J₀ + 3) * sh.L₀ : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_mul]
        exact_mod_cast (show L₀ * (st.length + 3) ≤ (sh.J₀ + 3) * sh.L₀ by
          rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL)
      calc (L₀ : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((st.length + 3 : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ 128)⁻¹))
          = (2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((L₀ : ℕ) : ℝ≥0∞) * ((st.length + 3 : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ 128)⁻¹) := by ring
        _ ≤ _ := by gcongr
    exact h1.trans ((errG_le_εI hadm).trans εI_coe.le)
  have he1 : e < 1 := lt_of_le_of_lt heI εI_lt_one
  have he : e + 0 ≤ εI := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ringBodyAt n sh.gRing sl st) :=
    (noMoves_sampleN 33).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ringBodyAt n sh.gRing sl st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBodyAt n sh.gRing sl st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs ↦ (VerifierProgram.require (powOK sh.gRing (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (claimOfAt n sl st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOK sh.gRing (l.headD 0) then
      (if Doomed C (A' (claimOfAt n sl st (ringOut6 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOK sh.gRing (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (claimOfAt n sl st (ringOut6 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK sh.gRing (f 0) ∧ A' (claimOfAt n sl st (outL (outOf33 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOK sh.gRing (f 0) ∧
          A' (claimOfAt n sl st (outL (outOf33 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
        A' (claimOfAt n sl st (outL (outOf33 f))) q).card ≤
          2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := by
      intro q hq
      refine (card_powOK_outOf33_le hg (fun y ↦ A' (claimOfAt n sl st (outL y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badRingAt_le n sh.M sl st hsl hlen (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6 × E2 ↦ A' (claimOfAt n sl st (outL y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOK sh.gRing (f 0) ∧ A' (claimOfAt n sl st (outL (outOf33 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
              A' (claimOfAt n sl st (outL (outOf33 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ _q ∈ hfin.toFinset,
            ((2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L₀ : ℝ≥0∞) *
            ((2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := escape_arith33 L₀ (st.length + 3) sh.gRing hg
  exact ((doomSep6 (εmax := εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

theorem ringSpecAt (n : ℕ) : Stmt.ringSpec6 (ringPhaseAt n) := by
  intro sh sl st hsl hJ hma C G hG hfin
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_of (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecAtDoom n hst hcard sh sl st hsl (by omega) le_rfl hma' stk (fun _ ↦ True)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

theorem ringPhaseAt_parent : ringPhaseAt 13 = ringPhase6 := rfl

theorem ringPhaseAt_tape : ringPhaseAt 12 = V.T24N.ringPhase24 := rfl

theorem ringSpec24 : Stmt.ringSpec6 V.T24N.ringPhase24 :=
  ringPhaseAt_tape ▸ ringSpecAt 12

end Lvm6
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace Lvm6.V.T24N

open RecursionFast Lvm Lvm.Replay LeanVM.Parameters Lvm6.Ty
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V.T24
open Lvm6.Node.R14 (placement24 tiOfLM24 staticOkT24_sound placeRingOf)
open Lvm6.Ring LeanVM.Protocol.Verifier

/-- The four claim-level facts that the fast opening consumes, in their existing `RetAll` form. -/
structure MAOK24 (inst : Inst24) : Prop where
  commit : ∀ sh, RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (commit6 sh)
  tree : ∀ sh x, RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (treeProgS24 sh x)
  sponge : ∀ sh, RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (spongePhase24 sh)
  typed : ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M)
    (typedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2)
  ring : ∀ sh sl st, (∀ c ∈ st, c.Multiaffine sh.M) →
    RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (ringPhase24 sh sl st)

theorem treeProgS24_ma (sh : Lvm6.Shape) (x : Hdr) :
    RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (treeProgS24 sh x) := by
  unfold treeProgS24
  split
  · refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
    exact eqClaims_multiaffine sh.M (treeCols24 (sh.logN + 1) x.h out.v)
  · trivial

theorem spongePhase24_ma (sh : Lvm6.Shape) :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (spongePhase24 sh) := by
  unfold spongePhase24
  split
  · unfold SP.spongeBodyP
    refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
    show ∀ c ∈ (SP.spSP placement24 o lk).claims, c.Multiaffine sh.M
    intro c hc
    simp only [SP.spSP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [SP.cYP, SP.cInP, SP.cMP, SP.cXP]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · trivial

theorem typedPhase24_ma (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    RetAll (fun out : List StackClaim6 ↦ ∀ c ∈ out, c.Multiaffine sh.M) (typedPhase24 sh Ti pw acc) := by
  unfold typedPhase24
  split
  · refine RetAll.bind (RetAll.mono (fun out hout ↦ ?_) (typedProgE_ma Ti L6 pw acc))
    show ∀ c ∈ out.1.map (recClaimG 18 T24.recOff24) ++ out.2, c.Multiaffine sh.M
    intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | hc
    · exact (isMA_above ⟨18, T24.recOff24⟩ (hout.1 c' hc') sh.M).multiaffine
    · exact (hout.2 c hc sh.M).multiaffine
  · trivial

theorem claimOf24_mle (M : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : ∀ c ∈ sl, c.pt.length = M)
    (h2 : sl.length = 2) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (claimOf24 sl st o) := by
  have h0 : sl.getD 0 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h1 : sl.getD 1 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine mle_batch M _ _ fun c hc ↦ ?_
  simp only [placeRingOf, List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc | rfl | hc
  · exact hst c (List.mem_of_mem_take hc)
  · exact ringOf_mle M _ (hlen _ h0) _ _
  · exact hst c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  · exact ringOf_mle M _ (hlen _ h1) _ _
  · exact hst c (List.mem_of_mem_drop hc)

theorem ringPhase24_ma (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (ringPhase24 sh sl st) := by
  have hm : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ringPhase24
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hok
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ ↦ ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ ↦ ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs ↦ ?_) _
    refine RetAll.bind ?_
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOf24_mle sh.M sl st _ hok.2.2.1 hok.2.2.2 hm)
    · trivial
  · trivial

theorem maok24 (inst : Inst24) : MAOK24 inst where
  commit := commit6_ma
  tree := treeProgS24_ma
  sponge := spongePhase24_ma
  typed := fun sh x ↦ typedPhase24_ma sh (inst x).1 (inst x).2.1 (inst x).2.2
  ring := ringPhase24_ma

theorem tw_treePh24 (sh : Lvm6.Shape) (x : Hdr) : TwinF PhF.dec (treeProgS24 sh x) (fTreePh24 sh x) := by
  have h := tw_bind (f := pure) (fg := fun t => VF.pure (treePhF t)) (tw_treeProgS24 sh x)
    (fun t => tw_pure (treePhF_dec t))
  intro π tr
  have h' := h π tr
  rwa [show (treeProgS24 sh x >>= pure) = treeProgS24 sh x from VerifierProgram.bind_ret _] at h'


end Lvm6.V.T24N
#print axioms Lvm6.Ty.typedSpec24
#print axioms Lvm6.SP.spongeSpec24
#print axioms Lvm6.ringSpec24
#print axioms Lvm6.V.T24N.maok24
