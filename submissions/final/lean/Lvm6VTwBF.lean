-- New for H6 (shape B, helper L3); C12 (H+): the fast shape-B program assembled from the phase twins, the fast decision `FBc`,
-- `FBc_eq` (= the replay decision `ProgB.FBspec` of the composed program), and the guarded runner `VSBc = VSBspec`.
import Lvm6VTwBProg
import Lvm6P17FV
import Lvm6UnionBV

/-!
# The fast shape-B decision and runner

* `MAOKB iB tyC` (the multiaffinity on 23 variables the opening's twin needs: claims 0 and 1, the sponge claims, the typed
  stack claims, kept by §6.5), `InstOkB i ev` (`Ti.Ok`, `TyLayOk`, `StreamRegs6`, `ev` computes `Φ_Q`).
* `fRestB`, `tw_restB`; **`fProgB`**, **`tw_progB`**; **`FBc`**, **`FBc_eq`**.
* **`VSBc g iB ev tyF`** (`VS6M Cert.magicB (toVB P17B) (FBc …)` (the version-3 header check) behind the flag `g`, else `ret false`), `VSBspec`, **`VSBc_eq`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

/-- **The multiaffinity the fast shape-B opening needs** (as `MAOK` for `prog6`). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  sponge : RetAll (fun t : Lvm6.TreeOut => ∀ c ∈ t.claims, c.Multiaffine P17B.M) SPB.spongeBodyB
  typed : ∀ x pB, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti (iB x).pwA ((iB x).pwB pB) (iB x).tabs (iB x).acc pB)
  ring : ∀ s p st, (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B s p st)

/-- **The instance facts the fast typed phase needs** (the deployed guard's, at the instance's `Ti`). -/
structure InstOkB (i : ProgB.InstB) (ev : List FE2 → FE2) : Prop where
  ok : i.Ti.Ok
  lay : TyLayOk i.Ti
  str : StreamRegs6 i.Ti
  phi : PhiOk ev i.Ti.Q i.Ti.lay

/-- **The fast program after `p_B` and claims 0 and 1** (`ProgB.restB`). -/
def fRestB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pB : List FE2) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyB fun s =>
  VF.bind (fTypedProgB i.Ti ev i.pwA (fun y => i.pwB (pB.map FE2.toE2) (FE2.toE2 y)) i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)
      pB) fun o =>
  VF.guard (decide (2 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseB P17B s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev : List FE2 → FE2) (hi : InstOkB (iB x) ev) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (pB : List FE2) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) (h1 : c1.dec.Multiaffine P17B.M) :
    TwinF id (ProgB.restB (iB x) (tyC x) (pB.map FE2.toE2) c0.dec c1.dec) (fRestB (iB x) ev tyF pB c0 c1) := by
  unfold ProgB.restB fRestB
  refine tw_bindRA tw_spongeBodyB hMA.sponge fun s hs => ?_
  have hT := tw_typedProgB hi.ok hi.lay hi.str hi.phi (iB x).pwA ((iB x).pwB (pB.map FE2.toE2))
    (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y))
    (fun _ => rfl) (iB x).tabs ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) pB (iB x).acc _
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2]) rfl
  refine tw_bindRA hT (hMA.typed x _) fun o ho => ?_
  have e : c0.dec :: c1.dec :: ((PhF.dec s).claims ++ tyC x (outBD o)) =
      (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec := by
    simp only [PhF.dec, ← hty o, List.map_cons, List.map_append]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | hc
    · exact h0
    · exact h1
    · exact hs c hc
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) (hMA.ring _ _ _ hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

/-- **The fast shape-B program** on the header view `x`. -/
def fProgB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitB fun c => fRestB (iB x) ev (tyF x) pB c.1 c.2

theorem tw_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (x : List UInt8) :
    TwinF id (ProgB.progB iB tyC x) (fProgB iB ev tyF (hdrView P17B x)) := by
  unfold ProgB.progB fProgB
  exact tw_bind (tw_e2Reads _) fun pB => tw_bindRA tw_commitB hMA.commit fun c h0 =>
    tw_restB iB tyC hMA _ ev (hi _) (tyF _) (hty _) pB c.1 c.2 h0.1 h0.2

/-! ## The decision -/

/-- The header bytes of a shape-B proof. -/
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (hdrLen (toVB P17B)))

theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]

/-- **The fast shape-B decision**: the fast program on the driver's transcript (oldest first), accepting when it
returns `true` with the transcript used up. -/
def FBc (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProgB iB ev tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FBc` is the replay decision of `progB`.** -/
theorem FBc_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (π : ByteArray) (acc : List NV) :
    FBc iB ev tyF π acc = ProgB.FBspec iB tyC π acc := by
  unfold FBc ProgB.FBspec
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have h := tw_progB iB tyC hMA ev hi tyF hty (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgB iB ev tyF (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (ProgB.progB iB tyC (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-! ## The runner -/

/-- **The computable shape-B runner** behind a flag `g` (L1b's `guardB`). -/
def VSBc (g : Bool) (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) : Lvm.T.SProg :=
  fun vk c π => if g = true then VS6M Cert.magicB (toVB P17B) (FBc iB ev tyF) vk c π else OProg.ret false

/-- The specified shape-B runner (`VS6M magicB` with the replay of `progB`). -/
noncomputable def VSBspec (g : Bool) (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Lvm.T.SProg :=
  fun vk c π => if g = true then VS6M Cert.magicB (toVB P17B) (ProgB.FBspec iB tyC) vk c π else OProg.ret false

/-- **`VSBc = VSBspec`**, when the flag gives the instance facts, the multiaffinity and the typed claims' twins. -/
theorem VSBc_eq (g : Bool) (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (ev : List FE2 → FE2)
    (tyF : Hdr → OutBF → List FClaim)
    (hg : g = true → MAOKB iB tyC ∧ (∀ x, InstOkB (iB x) ev) ∧ ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) :
    VSBc g iB ev tyF = VSBspec g iB tyC := by
  funext vk c π
  unfold VSBc VSBspec
  by_cases h : g = true
  · obtain ⟨hMA, hi, hty⟩ := hg h
    rw [if_pos h, if_pos h]
    congr 1
    funext π' acc
    exact FBc_eq iB tyC hMA ev hi tyF hty π' acc
  · rw [if_neg h, if_neg h]

end Lvm6.V
