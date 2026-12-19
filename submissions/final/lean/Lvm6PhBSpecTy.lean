-- Shape B typed phase at the stack level (`M = 22`, zero Hotwire, zero mini-bus):
-- from doom of `TStackB` to doom of `claimsOnStackB` (`[regionTotalB]`) on 22 variables.
import Lvm6PhBClaims
import Lvm6TyFollows
import Lvm6KBridge
import Lvm6FormatP17B

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 phiVarsE colOf colOf_getD)
open scoped ENNReal

/-! ## The pair of a stack (`M = 22`) -/

/-- **The candidate pair of a B stack** (`C_main` = the stack's `2^22` words; `C_rec` unused: zero). -/
def toPairBS (q : Lvm6.Stack) : Column 22 × Column 16 := (colOf 22 q, colOf 16 fun _ ↦ 0)

/-- The B stack of a stack's candidate pair is the stack on its `2^22` words. -/
theorem sOfB_toPairBS (q : Lvm6.Stack) (x : Fin (2 ^ 22)) : sOfB (toPairBS q) x = q x :=
  colOf_getD q x.isLt

theorem holds_sOfB_toPairBS (c : Lvm6.StackClaim6) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 22 c (sOfB (toPairBS q)) ↔ Lvm6.StackClaim6.Holds 22 c q := by
  unfold Lvm6.StackClaim6.Holds
  simp only [sOfB_toPairBS]

theorem bitHolds_toPairBS (c : Lvm6.BitClaim) (q : Lvm6.Stack) :
    c.Holds 22 (sOfB (toPairBS q)) ↔ c.Holds 22 q := by
  unfold Lvm6.BitClaim.Holds
  simp only [sOfB_toPairBS]

/-! ## The typed claims + the `W = h42` planes' bit-linear claim give `OutTrueB` -/

theorem outTrue_of_claimsB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (hTi : Ti.Ok) (hC : ComRegOk Ti)
    (pB : List E2) (out : OutB) (hry : out.ry2.length = yVars + 1) (q : Column 22 × Column 16)
    (hsW : (wBitOf out).Holds 22 (sOfB q))
    (h : ∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 22 c (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q :=
  holds_regionTotalB_and_wBit Ti pwA pwB hTi hC pB out hry q (h _ List.mem_cons_self) hsW

/-! ## The relation on a stack -/

/-- The static facts of a shape-B typed instance (`typedSpecInB` + `W = h42` `ComRegOk` hypotheses). -/
structure StaticB (Ti : TInst6) (acc : List E2 × E2) : Prop where
  ok : Ti.Ok
  /-- The accumulator point has the opening's length. Since the riders (R7) no shape-B statement reads this field;
  it is kept as a true fact of every deployed instance, so that `StaticB` and its constructors are unchanged. -/
  accLen : acc.1.length = phiVarsE
  comReg : ComRegOk Ti

/-- **The typed relation of shape B on a stack**: both copies' wiring relations and `acc_A` true. -/
def TStackB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (acc : List E2 × E2)
    (pB : List E2) (q : Lvm6.Stack) : Prop :=
  TGoodB Ti pwA pwB pB (toPairBS q) ∧ AccOkA Ti acc

section Spec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (acc : List E2 × E2) (pB : List E2)

/-- **The wiring's end claim of shape B on a stack**: the riders' claimed end value is the wiring summand of the
stack's two copies at the riders' points. -/
def WireEndB (hlay : Ti.lay.Ok Ti.Q) (pB : List E2) (o : KBB.RideOut) (q : Lvm6.Stack) : Prop :=
  (rideQ2 Ti.Q Ti.lay hlay (fun q : Lvm6.Stack ↦ zzB Ti pwA pwB pB (toPairBS q))).EndTrue q o

/-- **The sponge phase with the typed riders, as a doom transfer**: on a stack that is not both sponge-good and
typed-good, the sponge's claims, the wiring's end claim and `acc_A` cannot all hold. -/
theorem spongeRideDoomB (hs : StaticB Ti acc) :
    Lvm6.DoomSpec Lvm6.SPB.spongeBodyD
      (fun q ↦ Lvm6.SPB.SGoodD q ∧ TStackB Ti pwA pwB acc pB q)
      (fun out q ↦ Lvm6.SPB.HoldsD out.1 q ∧ WireEndB Ti pwA pwB hs.ok.1 pB out.2 q ∧ AccOkA Ti acc) :=
  Lvm6.K.doomSpec_of fun {β} _ _ hst hcard stk R ↦
    ⟨(Lvm6.SPB.bodySpecD hst hcard stk
      (rideQ2 Ti.Q Ti.lay hs.ok.1 (fun q : β ↦ zzB Ti pwA pwB pB (toPairBS (stk q))))
      (fun q ↦ AccOkA Ti acc ∧ R q)).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨hg, hz, ha, hR⟩ ↦
      ⟨⟨hg, fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hs.ok.1 _ hz t ht, ha⟩, hR⟩)
    (fun _ _ hd ↦ Doomed.mono hd fun _ ⟨⟨hh, he, ha⟩, hR⟩ ↦ ⟨hh, he, ha, hR⟩) le_rfl le_rfl le_rfl⟩

open Classical in
/-- The typed end on one subsingleton candidate set of stacks. -/
noncomputable def typedEndSpecOneB (hs : StaticB Ti acc) (o : KBB.RideOut) (hry : o.ry.length = yVars)
    (R : Lvm6.Stack → Prop) (S : Set Lvm6.Stack) :
    Spec (typedEndB Ti pwA pwB acc pB o)
      (Doomed (fun _ ↦ S) (fun q ↦ WireEndB Ti pwA pwB hs.ok.1 pB o q ∧ AccOkA Ti acc ∧ R q))
      (fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 22 × Column 16) := toPairBS '' S
  let R' : Column 22 × Column 16 → Prop := fun p ↦ ∃ q ∈ S, toPairBS q = p ∧ R q
  refine (typedEndSpecInB Ti pwA pwB acc pB R' S' hs.ok o hry).mono
    (fun h hp p hp' hA ↦ ?_)
    (fun out h hD ↦ ⟨hD.1, fun q hqS hq ↦ hD.2 (toPairBS q) ⟨q, hqS, rfl⟩ ⟨hq.1, q, hqS, rfl, hq.2⟩⟩)
    le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp q' hq'S ⟨by subst hq'p; exact hA.1, hA.2.2, hRq'⟩

open Classical in
/-- **The typed end of shape B at the stack level**: on candidate sets fixed along `G`, doom of "the wiring's end
claim, `acc_A` and `R`" becomes doom of "`wBitOf` holds ∧ every typed stack claim holds ∧ R". -/
noncomputable def typedEndDoomB (hs : StaticB Ti acc) (o : KBB.RideOut) (hry : o.ry.length = yVars)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) :
    Spec (typedEndB Ti pwA pwB acc pB o)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ WireEndB Ti pwA pwB hs.ok.1 pB o q ∧ AccOkA Ti acc ∧ R q) h)
      (fun out h ↦ Doomed C (fun q ↦ (wBitOf out).Holds 22 q ∧
        (∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 22 c q) ∧ R q) h)
      Lvm6.εI 0 0 :=
  (Lvm.M3.Spec.glue C G hCG fun S ↦ typedEndSpecOneB Ti pwA pwB acc pB hs o hry R S).mono
    (fun _ hp ↦ ⟨hp.1, hp.2⟩)
    (fun out _ hp q hq hA ↦ hp.2 q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok hs.comReg pB out hp.1 (toPairBS q)
      ((bitHolds_toPairBS (wBitOf out) q).mpr hA.1)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.2.1 c hc)), hA.2.2⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
