-- Composed specification of the shape-B program `Lvm6.Subfield32.SpecB.progB` (`A3b` Wave 6: `M_32 = 22`,
-- `L₀ = 2326`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`), Direct-Frobenius-SP + Merged-W-Frob `frobEndB` (`G(1) E(31)`),
-- single `4×8` `frobCombine` bundle, `Subfield32.low` on `ballDB`, `εIB = 2047·2^-139`).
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
open Lvm6.Ty (phiVarsE)
open scoped ENNReal

/-- The seam as a shape-indexed interface. -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of a two-circuit instance (lifted to `M_32 = 22`). -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 :=
  fun o ↦ PhB.claimsOnStackB i.Ti0 i.Ti1 o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- Membership in `Subfield32.low` on all `2^22` indices of a `GF(2^32)` stack `q32`. -/
def IsLowB (q32 : Stack) : Prop := ∀ idx < 2 ^ 22, q32 idx ∈ Lvm6.Subfield32.low

/-- **A good shape-B `GF(2^32)` stack** (zero `p_B`): `SGoodB` and `TStackB` (`Ti0` + `Ti1`). -/
def GoodPB (i : ProgB.InstB) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q32

/-- **What an accepting shape-B history gives**: pinned, and a good candidate in `IDBc.cands`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧
    ∃ q32 ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, GoodPB i q32

/-- **The ring/opening facts**: a multiaffine claim tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.GWB cl h

theorem P17B_M : P17B.M = 22 := rfl
theorem P17B_L₀ : P17B.L₀ = 2905 := rfl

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
/-- Lift a subsingleton-candidate `Spec` at `εS` with an output predicate `Q` to `IDBc.cands` framed with `JTB c0 c1`. -/
private noncomputable def liftSubsingletonB {α : Type} {p : VerifierProgram α}
    {Pre' : Stack → Prop} {Post' : α → Stack → Prop} {Q : α → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
      ∀ (stk : β → Stack),
        Spec p (Doomed C fun q ↦ Pre' (stk q)) (fun out h ↦ Q out ∧ Doomed C (fun q ↦ Post' out (stk q)) h)
          Lvm.ASM.εS 0 0)
    (hnc : Stmt.noCommit p) (c0 c1 : StackClaim6) :
    Spec p (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands Pre' h)
      (fun out h ↦ Q out ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (Post' out) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 := by
  let C := Lvm6.Subfield32.Deployed.IDBc.cands
  let G := Lvm6.Subfield32.Deployed.IDBc.pinned
  let C' : List Ev → Set Stack := fun h₀ ↦ {q | G h₀ ∧ q ∈ C h₀}
  have hsub' : ∀ h₀, (C' h₀).Subsingleton := fun h₀ _ ha _ hb ↦
    Lvm6.Subfield32.Deployed.IDBc.pinned_sub h₀ ha.1 ha.2 hb.2
  have hfin : ∀ h₀, Finite ↥(C' h₀) := fun h₀ ↦ (hsub' h₀).finite.to_subtype
  have hcard : ∀ h₀ (hh : List Ev), (Set.univ : Set ↥(C' h₀)).ncard ≤ 1 := fun h₀ _ ↦ by
    rw [Set.ncard_univ]
    haveI : Subsingleton ↥(C' h₀) := (Set.subsingleton_coe _).2 (hsub' h₀)
    haveI := hfin h₀
    exact Finite.card_le_one_iff_subsingleton.2 inferInstance
  let S : ∀ h₀ : List Ev, Spec p
      (Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Pre' q.1))
      (fun out hist ↦ Q out ∧ Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Post' out q.1) hist)
      Lvm.ASM.εS 0 0 :=
    fun h₀ ↦ @H ↥(C' h₀) (hfin h₀) (fun _ ↦ Set.univ) (fun _ _ _ ↦ rfl) (hcard h₀) Subtype.val
  have hbase : Spec p (fun h ↦ G h ∧ Doomed C Pre' h) (fun out h ↦ Q out ∧ Doomed C (Post' out) h)
      Lvm.ASM.εS 0 0 := by
    refine {
      D := fun h₀ l ↦ G h₀ ∧ (S h₀).D h₀ l
      V := fun h₀ l ↦ if G h₀ then (S h₀).V h₀ l else 1
      le_one := ?_, start_D := ?_, start_V := ?_, read := ?_, grind := ?_, commit := ?_,
      sample := ?_, query := ?_, moveEnd := ?_, retEnd := ?_, retDoom := ?_, post := ?_,
      bound := ?_ }
    · intro h₀ l; split_ifs; exact (S h₀).le_one h₀ l; exact le_rfl
    · intro h₀ hP; exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq⟩
    · intro h₀ hP; simp only [ite_eq_left hP.1]; exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq
    · intro h₀ l k x hl ha hD; exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
    · intro h₀ l b k hl ha hD; exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
    · intro h₀ l ht w k word hl ha hw hD; exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
    · intro h₀ l k hl ha
      by_cases hg : G h₀
      · simp only [ite_eq_left hg]; exact (S h₀).sample hl ha
      · simp only [ite_eq_right hg]
        rw [Finset.sum_const, Finset.card_univ, nsmul_one]
        exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _))
    · intro h₀ l i ps k rows hl ha hans
      by_cases hg : G h₀
      · simp only [ite_eq_left hg]; exact (S h₀).query hl ha hans
      · simp only [ite_eq_right hg, le_refl]
    · intro h₀ l q hl ha hm hD
      by_cases hg : G h₀
      · simp only [ite_eq_left hg]; exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
      · simp only [ite_eq_right hg, le_refl]
    · intro h₀ l a hl ha hD
      by_cases hg : G h₀
      · simp only [ite_eq_left hg]; exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
      · simp only [ite_eq_right hg, le_refl]
    · intro h₀ l a hl ha hD
      simp only [ite_eq_left hD.1]; exact (S h₀).retDoom hl ha hD.2
    · intro h₀ l a hl ha hD
      have hp := (S h₀).post hl ha hD.2
      refine ⟨hp.1, fun q hq hh ↦ ?_⟩
      dsimp only [C] at hq
      rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hD.1] at hq
      exact hp.2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) hh
    · intro h₀ l hl hne hm hD
      simp only [ite_eq_left hD.1]; exact (S h₀).bound hl hne hm hD.2
  exact (hbase.frame (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (hnc h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩)
    (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩) Params17BS.eps25_le_εIB le_rfl le_rfl

/-- The sponge phase on `IDBc.cands`, preserving `KBB.SpongeShapeB 13 out.spClaim` and `JTB c0 c1`. -/
noncomputable def spongePhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec SPB.spongeBodyB
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ SPB.SGoodB q ∧ R q) h)
      (fun out h ↦ KBB.SpongeShapeB 13 out.spClaim ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ out.Holds 22 q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  liftSubsingletonB (fun C hst hcard stk ↦ SPB.bodySpecB hst hcard stk (fun q ↦ R (stk q)))
    SPB.spongeBodyB_noCommit c0 c1

/-- The Direct-Frobenius end phase on `IDBc.cands`, framed with `JTB c0 c1`. -/
noncomputable def frobEndPhaseB (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 13 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) (c0 c1 : StackClaim6)
    (R : Stack → Prop) (hlow : ∀ q, R q → IsLowB q) :
    Spec (ProgB.frobEndB sp o)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 13 (Lvm6.Tower32.unpackStack32 q)) 4) 13
            sp.1.point sp.1.weights = sp.1.value ∧
          KBB.claimSumB (KBB.topStateOf 13 (Lvm6.Tower32.unpackStack32 q) (SPB.yOfB (Lvm6.Tower32.unpackStack32 q))) 13
            sp.2.point sp.2.weights = sp.2.value ∧
          PhB.wBitTrue q o.ry o.c0 o.c1 = o.wEval) ∧ R q) h)
      (fun fb h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ fb.Holds 22 q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  (liftSubsingletonB (Q := fun _ ↦ True)
    (fun C hst hcard stk ↦ (frobEndSpecB hst hcard sp hsp o hry stk (fun q ↦ R (stk q))
      (fun q hR ↦ hlow (stk q) hR)).mono (fun _ h ↦ h) (fun _ _ h ↦ ⟨trivial, h⟩) le_rfl le_rfl le_rfl)
    (frobEndB_noCommit sp o) c0 c1).mono (fun _ h ↦ h) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)

/-- The typed phase on the candidates, framed with `JTB c₀ c₁`. -/
noncomputable def typedPhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec (PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ R q) h)
      (fun out h ↦ out.ry.length = Lvm.Typed.yVars ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.wBitTrue q out.ry out.c0 out.c1 = out.wEval ∧
          (∀ c ∈ tyOf i out, c.Holds 22 q) ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedDoomB i.Ti0 i.Ti1 i.pwA i.pwB i.acc hs Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)
      (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)
      (fun _ hj ↦ jt_ofB hj)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append
      (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩) Params17BS.eps25_le_εIB le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (shape B's `doomChain`, zero `p_B`, Direct-Frobenius + Merged-W). -/
noncomputable def doomChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  (((spongePhaseB c0 c1 (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q)).mono
    (fun _ hp ↦ ⟨hp.1, fun q hq ⟨hS, hT⟩ ↦ hp.2 q hq ⟨hS, hT⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 22) spongeBodyB_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 22 then
  if hsp : KBB.SpongeShapeB 13 s.spClaim then
  (((typedPhaseB i hs c0 c1 (fun q ↦ s.Holds 22 q ∧ IsLowB q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp ↦ ⟨hp.1.2.2, hp.1.2.1.mono fun _ hq ↦ ⟨hq.2.1, hq.1⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  if hry : o.ry.length = Lvm.Typed.yVars then
  (((frobEndPhaseB s.spClaim hsp o hry c0 c1
      (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ (∀ c ∈ s.claims, c.Holds 22 q) ∧ IsLowB q)
      (fun _ h ↦ h.2.2)).retInv
    (fun fb ↦ fb.Multiaffine 22) (frobEndB_ma s.spClaim o).ret).mono
    (fun _ hp ↦ ⟨hp.1.2.2, hp.1.2.1.mono fun _ ⟨⟨hsp1, hsp2, hwH⟩, htyH, hclH, hlow⟩ ↦
      ⟨hwH, htyH, ⟨hsp1.symm, hsp2.symm, hclH⟩, hlow⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 22 then
  ((Spec.require (c := 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fb.Holds 22 q ∧ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ (∀ c ∈ s.claims, c.Holds 22 q) ∧ IsLowB q) h ∧
        JTB c0 c1 h) ∧ 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBH P17B fb (c0 :: c1 :: (s.claims ++ tyOf i o)) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨⟨hfbH, hst⟩, hlow⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfbH, (fun c hc' ↦ hst c (by simp [hc'])),
              (fun c hc' ↦ hst c (by simp [hc'])), fun idx hidx ↦ hlow ⟨idx, hidx⟩⟩⟩,
          ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun h hp ↦ ⟨hp.2.2, fun q hq hclQ ↦ hp.1.2 q hq ⟨hclQ, fun x ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hry hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsp hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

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
/-- **The good-candidate branch with the ring's and the opening's facts** (zero `p_B`, `ballDB_mem_low`). -/
noncomputable def extChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1) (ExtTB i c0 c1)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((extTBSpec SPB.spongeBodyB SPB.spongeBodyB_noCommit i c0 c1).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 22) spongeBodyB_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 22 then
  (((extTBSpec _ (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc) i c0 c1).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((extTBSpec (ProgB.frobEndB s.spClaim o) (frobEndB_noCommit s.spClaim o) i c0 c1).retInv
    (fun fb ↦ fb.Multiaffine 22) (frobEndB_ma s.spClaim o).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 22 then
  ((Spec.require (c := 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 c1 h ∧ 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBHU P17B fb (c0 :: c1 :: (s.claims ++ tyOf i o)) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0 c1) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun h hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          let hl := fun x : Fin (2 ^ 22) ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hl hcl).2 c0 (by simp), (hp.1.2 q hq hl hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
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
/-- **The composed specification of the shape-B program** (`SIB` core, zero `p_B`). -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti0 (iB (hdrView P17B x)).Ti1 (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((Lvm6.Subfield32.Deployed.commitSpecB.retInv
      (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if h0 : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restSpecB (iB (hdrView P17B x)) hs c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
