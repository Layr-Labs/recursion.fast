import DPackBTrace
import CombinedCommit
import Subfield32Spec
import Lvm6VBChain
-- New for H6 (shape B, helper L1e; C12 H+: the pointer slice claim): the composed specification of the shape-B
-- program `Lvm6.Subfield32.SpecB.progB` (item 4, SIB; twin of `spec6G`/`extChainG`): `p_B` read first (a commit-free prefix), §6.1
-- (`commitSpecB`), then either a good candidate is already there (kept, and the ring/opening facts `RGB` are added)
-- or doom runs sponge → typed → `J₀` → §6.5 → §6.6 to rejection. Seam: `Lvm6.Subfield32.Deployed.IDBc` (= `IDB` once L2's claim-0 fix
-- lands).
import Lvm6VBCommit
import Lvm6VBRing
import Lvm6PhBSpecTyF
import Lvm6WOBGW
import Lvm6VTwBMA
import Lvm6AsmSpec

/-!
# `SIB`: the composed specification at shape B

* `GoodPB i pB q` (sponge relation ∧ `TStackB` at `p_B`), **`ExtB i h`** (pinned ∧ a candidate good at some `p_B` of
  43 entries), **`RGB h`** (a multiaffine claim tied to the candidates and the opening's facts `GWB` for it).
* `spongeDoomB`, `doomChainB`, `extChainB`, `restSpecB`, **`specB`**:
  `Spec (progB iB tyB x) (h = []) (b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) εI 0 0`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.Subfield32.Snd
open Lvm6.VB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open Lvm6.Ty (phiVarsE)
open scoped ENNReal

/-- The seam as a shape-indexed interface (for `JT`/`phaseSpec`). -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of an instance. -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 := fun o ↦ PhB.claimsOnStackB i.Ti o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ Lvm6.Subfield32.Snd.tyOf (iB x)

/-- **A stack good at `p_B`**: the two-half sponge relation and the typed relation of shape B. -/
def GoodPB (i : ProgB.InstB) (pB : List E2) (q : Stack) : Prop :=
  SPB.SGoodB q ∧ PhB.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q

/-- **What an accepting shape-B history gives**: pinned, and a candidate good at some `p_B`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ ∃ q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, ∃ pB : List E2, pB.length = phiVarsE ∧ Lvm6.Subfield32.Snd.GoodPB i pB q

/-- **The ring/opening facts**: a multiaffine claim tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 23 ∧ (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.PackB.GWB cl h

theorem P17B_M : P17B.M = 23 := rfl
theorem P17B_L₀ : P17B.L₀ = 282 := rfl

/-- **The sponge body's doom transfer** (WP S's `DoomSpec` form). -/
theorem spongeDoomB : DoomSpec SPB.spongeBodyB SPB.SGoodB (fun o q ↦ o.Holds 23 q) :=
  K.doomSpec_of fun C hst hcard stk R ↦ ⟨SPB.bodySpecB hst hcard stk R⟩

theorem jt_ofB {c0 : StackClaim6} {h : List Ev} (hj : JT Lvm6.Subfield32.Snd.IB P17B c0 h) : ∃ W, firstWord h = some W := by
  have h1 := hj.2.1
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩
  · rw [hc] at h1; simp at h1
  · exact ⟨c.2.2, rfl⟩

private theorem tied_pin (c0 : StackClaim6) (h : List Ev) (hj : JT Lvm6.Subfield32.Snd.IB P17B c0 h) :
    {q | q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h ∧ c0.Holds 23 q}.Subsingleton := fun _ hi _ hk ↦
  Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1 ((hj.2.2 _ hi.1).mp hi.2) ((hj.2.2 _ hk.1).mp hk.2)

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.tabs i.acc) (pB : List E2) (hpB : pB.length = phiVarsE)

/-- The typed phase on the candidates, framed with `JT c₀`. -/
noncomputable def typedPhaseB (c0 : StackClaim6) (R : Stack → Prop) :
    Spec (PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB)
      (fun h ↦ JT Lvm6.Subfield32.Snd.IB P17B c0 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q ∧ R q) h)
      (fun out h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ ((∀ c ∈ Lvm6.Subfield32.Snd.tyOf i out, c.Holds 23 q) ∧ out.ptr.Holds 23 q) ∧ R q) h ∧ JT Lvm6.Subfield32.Snd.IB P17B c0 h) εI 0 0 :=
  ((PhB.typedDoomB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB hs hpB Lvm6.Subfield32.Deployed.IDBc.cands R (JT Lvm6.Subfield32.Snd.IB P17B c0)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1) (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)
      (fun _ hj ↦ Lvm6.Subfield32.Snd.jt_ofB hj)).frame
    (JT Lvm6.Subfield32.Snd.IB P17B c0) (fun h₀ l hr hj ↦ jt_append (I := Lvm6.Subfield32.Snd.IB) P17B
      (PhB.typedProgB_nc i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (shape B's `doomChain`). -/
noncomputable def doomChainB (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (Lvm6.Subfield32.SpecB.restB i (Lvm6.Subfield32.Snd.tyOf i) pB c0)
      (fun h ↦ JT Lvm6.Subfield32.Snd.IB P17B c0 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (Lvm6.Subfield32.Snd.GoodPB i pB) h) (fun b _ ↦ b = false) εI 0 0 :=
  ((phaseSpec (I := Lvm6.Subfield32.Snd.IB) P17B Lvm6.Subfield32.Snd.spongeDoomB SPB.spongeBodyB_noCommit c0
      (fun q ↦ PhB.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q)).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 23) spongeBodyB_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 23 then
  (((Lvm6.Subfield32.Snd.typedPhaseB i hs pB hpB c0 (fun q ↦ s.Holds 23 q)).retInv
    (fun o ↦ ∀ c ∈ Lvm6.Subfield32.Snd.tyOf i o, c.Multiaffine 23)
    (PhB.typedProgB_ma i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB 23).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2, hq.1⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ Lvm6.Subfield32.Snd.tyOf i o, c.Multiaffine 23 then
  ((Spec.require (c := 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ ((∀ c ∈ Lvm6.Subfield32.Snd.tyOf i o, c.Holds 23 q) ∧ o.ptr.Holds 23 q) ∧ s.Holds 23 q) h ∧
        JT Lvm6.Subfield32.Snd.IB P17B c0 h) ∧ 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBH P17B s.slices o.ptr (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)) (by omega)
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | hc' | hc'
            · exact h0
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball (JT Lvm6.Subfield32.Snd.IB P17B c0)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1) (tied_pin c0)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨hp.1.2, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨⟨hsl, hpt⟩, hst⟩ := hq
            exact ⟨hst c0 (by simp), ⟨fun c hc' ↦ hst c (by simp [hc']), hpt⟩, hsl,
              fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 23 then
        (Lvm6.Subfield32.Deployed.PackB.admitted cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The good-candidate branch -/

theorem extB_append {i : ProgB.InstB} {h₀ : List Ev} (l : List Ev) (h : Lvm6.Subfield32.Snd.ExtB i h₀) : Lvm6.Subfield32.Snd.ExtB i (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1, by rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1]; exact h.2⟩

/-- `Lvm6.Subfield32.Snd.ExtB`, one commitment, claim 0 tied. -/
def ExtTB (i : ProgB.InstB) (c0 : StackClaim6) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Snd.ExtB i h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.IDBc.Tied 23 c0 h

theorem extTB_append {i : ProgB.InstB} {c0 : StackClaim6} {h₀ l : List Ev} (hl : commits l = [])
    (h : Lvm6.Subfield32.Snd.ExtTB i c0 h₀) : Lvm6.Subfield32.Snd.ExtTB i c0 (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Snd.extB_append l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
    OpeningIface.Tied.append l h.1.1 h.2.2⟩

/-- A phase that commits nothing keeps `Lvm6.Subfield32.Snd.ExtTB`. -/
noncomputable def extTBSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (i : ProgB.InstB)
    (c0 : StackClaim6) : Spec p (Lvm6.Subfield32.Snd.ExtTB i c0) (fun _ h ↦ Lvm6.Subfield32.Snd.ExtTB i c0 h) εI 0 0 :=
  ((specTriv p).frame (Lvm6.Subfield32.Snd.ExtTB i c0) fun h₀ l hr h ↦ Lvm6.Subfield32.Snd.extTB_append (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section ChainG

variable (i : ProgB.InstB) (pB : List E2)

open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`extChainG`'s twin). -/
noncomputable def extChainB (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (Lvm6.Subfield32.SpecB.restB i (Lvm6.Subfield32.Snd.tyOf i) pB c0) (Lvm6.Subfield32.Snd.ExtTB i c0) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB i h ∧ Lvm6.Subfield32.Snd.RGB h) εI 0 0 :=
  ((Lvm6.Subfield32.Snd.extTBSpec SPB.spongeBodyB SPB.spongeBodyB_noCommit i c0).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 23) spongeBodyB_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 23 then
  (((Lvm6.Subfield32.Snd.extTBSpec _ (PhB.typedProgB_nc i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB) i c0).retInv
    (fun o ↦ ∀ c ∈ Lvm6.Subfield32.Snd.tyOf i o, c.Multiaffine 23)
    (PhB.typedProgB_ma i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB 23).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ Lvm6.Subfield32.Snd.tyOf i o, c.Multiaffine 23 then
  ((Spec.require (c := 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ Lvm6.Subfield32.Snd.ExtTB i c0 h ∧ 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBHU P17B s.slices o.ptr (c0 :: (s.claims ++ Lvm6.Subfield32.Snd.tyOf i o)) (by omega)
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | hc' | hc'
            · exact h0
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball (JT Lvm6.Subfield32.Snd.IB P17B c0) (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1) (tied_pin c0)).frame
        (Lvm6.Subfield32.Snd.ExtTB i c0) fun h₀ l hr hj ↦ Lvm6.Subfield32.Snd.extTB_append (ringPhaseB_noCommit P17B _ _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.1.2⟩, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.PackB.openGood cl).some.frame
        (fun h ↦ Lvm6.Subfield32.Snd.ExtB i h ∧ cl.Multiaffine 23 ∧ ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨Lvm6.Subfield32.Snd.extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp))⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After `p_B` and the commitment**: a good candidate already (`Lvm6.Subfield32.Snd.extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.tabs i.acc) (pB : List E2)
    (hpB : pB.length = phiVarsE) (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (Lvm6.Subfield32.SpecB.restB i (Lvm6.Subfield32.Snd.tyOf i) pB c0)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.IDBc.Tied 23 c0 h)
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB i h ∧ Lvm6.Subfield32.Snd.RGB h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (Lvm6.Subfield32.Snd.ExtTB i c0)
    (fun h ↦ JT Lvm6.Subfield32.Snd.IB P17B c0 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (Lvm6.Subfield32.Snd.GoodPB i pB) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (Lvm6.Subfield32.Snd.doomChainB i hs pB hpB c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact Lvm6.Subfield32.Snd.extChainB i pB c0 h0
  · by_cases he : Lvm6.Subfield32.Snd.ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, pB, hpB, hg⟩⟩

open Classical in
/-- **The composed specification of the shape-B program** (SIB's core), any instance map with static facts. -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti (iB (hdrView P17B x)).tabs (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (Lvm6.Subfield32.Snd.tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (iB (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h) εI 0 0 :=
  ((Lvm6.Mb.e2ReadsSpecP (εmax := εI) (T := 0) (fun h ↦ commits h = [])
      (fun h x hp ↦ by rw [VerifierProgram.commits_app, hp]; rfl) zero_le 42).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pB ↦
  if hpB : pB.length = phiVarsE then
    ((Lvm6.Subfield32.Deployed.commitSpecB.retInv (fun c0 ↦ c0.Multiaffine 23) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if h0 : c0.Multiaffine 23 then
      (Lvm6.Subfield32.Snd.restSpecB (iB (hdrView P17B x)) hs pB hpB c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hpB hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
