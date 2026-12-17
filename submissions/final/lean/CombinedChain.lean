-- Composed specification of the Step-16 `1-SP` program `Lvm6.Subfield32.SpecB.progB`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `L₀ = 2527`, `J₀ = 4`, `SP-NO-SEG0` `frobEndB` (`G(2), E(31)`),
-- `Phi_both` (`tiPure4` + `tiLeaf4Copy1`), `4×8` `frobCombine` 13 draws, `Subfield32.low` on `ballDB`).
import CombinedCommit
import Subfield32Spec
import Lvm6VBRing
import Lvm6PhBSpecTyF
import Lvm6VTwBMA
import Lvm6AsmSpec

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open scoped ENNReal

/-- The seam as a shape-indexed interface. -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of a two-circuit instance (lifted to `M_32 = 21`). -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 :=
  fun o ↦ PhB.claimsOnStackB i.Ti0 i.Ti1 o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- Membership in `Subfield32.low` on all `2^21` indices of a `GF(2^32)` stack `q32`. -/
def IsLowB (q32 : Stack) : Prop := ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low

/-- **A good Step-16 `1-SP` `GF(2^32)` stack**: `SGoodB` (`29/32` sponge rows) and `TStackB` (`Ti0` + `Ti1` + `Φ_both`). -/
def GoodPB (i : ProgB.InstB) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q32

/-- **What an accepting Step-16 `1-SP` history gives**: pinned, and a good candidate in `IDBc.cands`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧
    ∃ q32 ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, GoodPB i q32

/-- **The ring/opening facts**: a multiaffine claim on 21 vars tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 21 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.GWB cl h

theorem P17B_M : P17B.M = 21 := rfl
theorem P17B_L₀ : P17B.L₀ = 2527 := rfl

/-- **The pin, one commitment and both OOD claims tied** (`JT` for shape B's pair of claims). -/
def JTB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem jtB_append {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JTB c0 c1 h₀) :
    JTB c0 c1 (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    Lvm6.Subfield32.Deployed.TiedB.append l h.1 h.2.2⟩

theorem jt_ofB {c0 c1 : StackClaim6} {h : List Ev} (hj : JTB c0 c1 h) : ∃ W, firstWord h = some W := by
  have h1 := hj.2.1
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩
  · rw [hc] at h1; simp at h1
  · exact ⟨c.2.2, rfl⟩

open Classical in
/-- Lift any subsingleton (`L₀ = 1`) doom spec on finite `β` to a generic candidate family `C` under `G`. -/
private noncomputable def glueSubsingletonB {α : Type} {p : VerifierProgram α}
    {Pre' R' : Stack → Prop} {Post' : α → Stack → Prop} {Q : α → Prop} {ε : ℝ≥0∞}
    (H : ∀ {β : Type} [Finite β] (C' : List Ev → Set β), Stable C' → (∀ hh, (C' hh).ncard ≤ 1) →
      ∀ (stk : β → Stack),
        Spec p (Doomed C' fun q ↦ Pre' (stk q) ∧ R' (stk q))
          (fun out hh ↦ Q out ∧ Doomed C' (fun q ↦ Post' out (stk q) ∧ R' (stk q)) hh) ε 0 0)
    (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hsub : ∀ h, G h → (C h).Subsingleton) :
    Spec p (fun h ↦ G h ∧ Doomed C (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed C (fun q ↦ Post' out q ∧ R' q) h) ε 0 0 := by
  let F : ∀ S : Set Stack, Spec p
      (fun h ↦ S.Subsingleton ∧ Doomed (fun _ ↦ S) (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed (fun _ ↦ S) (fun q ↦ Post' out q ∧ R' q) h) ε 0 0 :=
    fun S ↦
      if hS : S.Subsingleton then
        haveI : Finite ↥S := hS.finite.to_subtype
        have hcard : ∀ _ : List Ev, (Set.univ : Set ↥S).ncard ≤ 1 := fun _ ↦ by
          rw [Set.ncard_univ, Nat.card_coe_set_eq]
          by_cases he : S = ∅
          · simp [he]
          · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
            have hEq : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hS hy hx⟩
            rw [hEq]; simp
        (H (fun _ ↦ (Set.univ : Set ↥S)) (fun _ _ _ ↦ rfl) hcard Subtype.val).mono
          (fun _ hp q _ hq ↦ hp.2 q.1 q.2 hq)
          (fun out _ hp ↦ ⟨hp.1, fun q hq hA ↦ hp.2 ⟨q, hq⟩ (Set.mem_univ _) hA⟩)
          le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono
    (fun h hp ↦ ⟨hp.1, hsub h hp.1, fun q hq hA ↦ hp.2 q hq hA⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq hA ↦ hp.2 q hq hA⟩) le_rfl le_rfl le_rfl

/-- The sponge phase on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def spongePhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec SPB.spongeBodyB
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ SPB.SGoodB q ∧ R q) h)
      (fun sp h ↦ (KBB.SpongeShapeB 12 sp ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands
          (fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
            (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧ R q) h) ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((glueSubsingletonB
      (fun C hst hcard stk ↦ SPB.spongeDoomB C hst hcard stk (fun q ↦ R (stk q)))
      Lvm6.Subfield32.Deployed.IDBc.cands
      Lvm6.Subfield32.Deployed.IDBc.pinned
      Lvm6.Subfield32.Deployed.IDBc.cands_append
      Lvm6.Subfield32.Deployed.IDBc.pinned_sub).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (SPB.spongeBodyB_noCommit h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

/-- The merged Direct-Frobenius end phase (`frobEndB`) on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def frobEndPhaseB (c0 c1 : StackClaim6)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) (R : Stack → Prop)
    (hlow : ∀ q, R q → IsLowB q) :
    Spec (ProgB.frobEndB sp o)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ (KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
            (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧
          PhB.wBitTrue q o.ry o.c0 o.c1 = o.wEval) ∧ R q) h)
      (fun fb h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ fb.Holds 21 q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((glueSubsingletonB
      (Pre' := fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
          (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧
        PhB.wBitTrue q o.ry o.c0 o.c1 = o.wEval)
      (R' := R)
      (Post' := fun fb q ↦ fb.Holds 21 q)
      (Q := fun _ ↦ True)
      (fun C hst hcard stk ↦
        (frobEndSpecB hst hcard sp hsp o hry stk (fun q ↦ R (stk q))
          (fun q hR ↦ hlow (stk q) hR)).mono
          (Pre' := Doomed C fun q ↦
            (KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 (stk q)))
              (SPB.yOfB (Lvm6.Tower32.unpackStack32 (stk q))) sp ∧
            PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R (stk q))
          (fun _ hd q hq ⟨⟨h1, h2, h3⟩, hR⟩ ↦ hd q hq ⟨⟨⟨h1.symm, h2.symm⟩, h3⟩, hR⟩)
          (fun _ _ hd ↦ ⟨trivial, hd⟩) le_rfl le_rfl le_rfl)
      Lvm6.Subfield32.Deployed.IDBc.cands
      Lvm6.Subfield32.Deployed.IDBc.pinned
      Lvm6.Subfield32.Deployed.IDBc.cands_append
      Lvm6.Subfield32.Deployed.IDBc.pinned_sub).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (frobEndB_noCommit sp o h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩) (fun _ _ hp ↦ ⟨hp.1.2, hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)

/-- The typed phase on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def typedPhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec (PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ R q) h)
      (fun out h ↦ (out.ry.length = Lvm.Typed.yVars ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands
          (fun q ↦ PhB.wBitTrue q out.ry out.c0 out.c1 = out.wEval ∧
            (∀ c ∈ tyOf i out, c.Holds 21 q) ∧ R q) h) ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedDoomB i.Ti0 i.Ti1 i.pwA i.pwB i.acc hs Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)
      (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)
      (fun _ hj ↦ jt_ofB hj)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append
      (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (Step-16 `1-SP` `doomChainB`). -/
noncomputable def doomChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  ((spongePhaseB c0 c1 (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ IsLowB q)).mono
    (fun _ hp ↦ ⟨hp.1, fun q hq ⟨hS, hT, _⟩ ↦ hp.2 q hq ⟨hS, hT⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sp ↦
  if hsp : KBB.SpongeShapeB 12 sp then
  (((typedPhaseB i hs c0 c1
      (fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
        (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧ IsLowB q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp ↦ ⟨hp.2, hp.1.2.mono fun _ ⟨hT, hSp, hL⟩ ↦ ⟨hSp, hT, hL⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : o.ry.length = Lvm.Typed.yVars ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  (((frobEndPhaseB c0 c1 sp hsp o hty.1
      (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) (fun _ h ↦ h.2)).retInv
    (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.2.mono fun _ ⟨⟨hSp, hW⟩, hTy, hL⟩ ↦ ⟨hW, hTy, hSp, hL⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((Spec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fb.Holds 21 q ∧ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) h ∧
        JTB c0 c1 h) ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      (((ringSpecBH P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty.2 c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono fun q hq ↦ by
            obtain ⟨⟨hfbQ, hst⟩, hlow⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfbQ,
              (fun c hc' ↦ hst c (by simp [hc'])), fun idx hidx ↦ hlow ⟨idx, hidx⟩⟩⟩,
          ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 21 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun h hp ↦ ⟨hp.2.2, fun q hq hclQ ↦
            hp.1.2 q hq ⟨hclQ, fun x ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty ⟨hp.1.1.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsp hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The good-candidate branch -/

theorem extB_append {i : ProgB.InstB} {h₀ : List Ev} (l : List Ev) (h : ExtB i h₀) : ExtB i (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1, by rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1]; exact h.2⟩

/-- `ExtB`, one commitment, both OOD claims tied. -/
def ExtTB (i : ProgB.InstB) (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ExtB i h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem extTB_append {i : ProgB.InstB} {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtTB i c0 c1 h₀) : ExtTB i c0 c1 (h₀ ++ l) :=
  ⟨extB_append l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
    Lvm6.Subfield32.Deployed.TiedB.append l h.1.1 h.2.2⟩

/-- A phase that commits nothing keeps `ExtTB`. -/
noncomputable def extTBSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (i : ProgB.InstB)
    (c0 c1 : StackClaim6) : Spec p (ExtTB i c0 c1) (fun _ h ↦ ExtTB i c0 c1 h) Params17BS.εIB_enn 0 0 :=
  ((specTriv p).frame (ExtTB i c0 c1) fun h₀ l hr h ↦ extTB_append (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section ChainG

variable (i : ProgB.InstB)

open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`ballDB_mem_low`). -/
noncomputable def extChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1) (ExtTB i c0 c1)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  (extTBSpec SPB.spongeBodyB SPB.spongeBodyB_noCommit i c0 c1).bind' fun sp ↦
  ((extTBSpec _ (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc) i c0 c1).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  (((extTBSpec _ (frobEndB_noCommit sp o) i c0 c1).retInv
    (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((Spec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 c1 h ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      (((ringSpecBHU P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0 c1) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 21 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun h hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          let hl := fun x : Fin (2 ^ 21) ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hl hcl).2 c0 (by simp), (hp.1.2 q hq hl hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtTB i c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomChainB i hs c0 c1 h0 h1).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainB i c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification of the Step-16 `1-SP` program** (`SIB` core). -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti0 (iB (hdrView P17B x)).Ti1 (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((Lvm6.Subfield32.Deployed.commitSpecB.retInv
      (fun c ↦ c.1.Multiaffine 21 ∧ c.2.Multiaffine 21) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if h0 : c.1.Multiaffine 21 ∧ c.2.Multiaffine 21 then
    (restSpecB (iB (hdrView P17B x)) hs c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
