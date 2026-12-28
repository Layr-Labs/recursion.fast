-- Composed specification of the shape-B program `Lvm6.Subfield32.SpecB.progB` (`M = 22`, `L₀ = 944`,
-- zero Hotwire, zero mini-bus, `rf7`: the typed sumchecks ride the sponge core, `rf6`: the Frobenius switch and the
-- one-draw batch, `εIB = 2023·2^-139`).
import CombinedCommit
import Subfield32Spec
import Lvm6VBRing
import Lvm6PhBSpecTyF
import Lvm6VTwBMA
import Lvm6AsmSpec

/-!
# `SIB`: the composed specification at shape B (`M = 22`)

* `GoodPB i pB q` (sponge relation ∧ `TStackB` at `p_B`), **`ExtB i h`** (pinned ∧ a candidate good at some `p_B` of
  `phiVarsE` entries), **`RGB h`** (a multiaffine claim on 22 variables tied to the candidates and `GWB` for it).
* `e2ReadSpec0`, `e2ReadsSpec0`, `spongePhaseRB`, `typedEndPhaseB` (`rf7`), `doomChainB`,
  `extChainB`, `restSpecB`, **`specB`**:
  `Spec (progB iB tyB x) (h = []) (b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) εI 0 0`.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open Lvm6.Ty (phiVarsE)
open scoped ENNReal

/-- The seam as a shape-indexed interface (for `JT`/`phaseSpec`). -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of an instance. -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 := fun o ↦ PhB.claimsOnStackB i.Ti o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- **A stack good at `p_B`**: the two-half sponge relation and the typed relation of shape B. -/
def GoodPB (i : ProgB.InstB) (pB : List E2) (q : Stack) : Prop :=
  SPB.SGoodD q ∧ PhB.TStackB i.Ti i.pwA (i.pwB pB) i.acc pB q

/-- **What an accepting shape-B history gives**: pinned, and a candidate good at some `p_B`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧
    ∃ q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, ∃ pB : List E2, pB.length = phiVarsE ∧ GoodPB i pB q

/-- **The ring/opening facts**: a multiaffine claim tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.GWB cl h

theorem P17B_M : P17B.M = 22 := rfl
theorem P17B_L₀ : P17B.L₀ = 1020 := rfl

/-- One `E2` read keeps any predicate preserved by `Ev.read`. -/
noncomputable def e2ReadSpec0 {εmax : ℝ≥0∞} (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) :
    Spec e2Read P (fun _ h ↦ P h) εmax 0 0 :=
  (Spec.readE (Post := fun _ h ↦ P h) hP zero_le).bind' fun x ↦
    Spec.ret (Post := fun _ h ↦ P h) (e2OfE x)

/-- `n` `E2` reads return `n` values and keep any predicate preserved by `Ev.read`. -/
noncomputable def e2ReadsSpec0 {εmax : ℝ≥0∞} (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) :
    (n : ℕ) → Spec (e2Reads n) P (fun xs h ↦ xs.length = n ∧ P h) εmax 0 0
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ P h) ([] : List E2)).mono
      (fun _ hp ↦ ⟨rfl, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 =>
    (e2ReadSpec0 P hP).bind' fun x ↦
      (e2ReadsSpec0 P hP n).bind' fun xs ↦
        (Spec.ret (Post := fun ys h ↦ ys.length = n + 1 ∧ P h) (x :: xs)).mono
          (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The pin, one commitment and both OOD claims tied** (`JT` for shape B's pair of claims). -/
def JTB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem jtB_append {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JTB c0 c1 h₀) :
    JTB c0 c1 (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    Lvm6.Subfield32.Deployed.TiedB.append l h.1 h.2.2⟩

/-- A phase's doom transfer on the candidates, framed with `JTB c₀ c₁` (`phaseSpec`'s twin). -/
noncomputable def phaseSpecB {α : Type} {p : VerifierProgram α} {Good : Stack → Prop}
    {Holds : α → Stack → Prop} (hD : DoomSpec p Good Holds) (hnc : Stmt.noCommit p)
    (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec p (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ Good q ∧ R q) h)
      (fun out h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ Holds out q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((hD Lvm6.Subfield32.Deployed.IDBc.cands R Lvm6.Subfield32.Deployed.IDBc.pinned Lvm6.Subfield32.Deployed.IDBc.cands_append Lvm6.Subfield32.Deployed.IDBc.pinned_sub).some.frame (JTB c0 c1)
    (fun h₀ l hr hj ↦ jtB_append (hnc h₀ l hr) hj)).mono (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩)
    (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

theorem jt_ofB {c0 c1 : StackClaim6} {h : List Ev} (hj : JTB c0 c1 h) : ∃ W, firstWord h = some W := by
  have h1 := hj.2.1
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩
  · rw [hc] at h1; simp at h1
  · exact ⟨c.2.2, rfl⟩

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)

/-- **The sponge body with the typed riders on the candidates**, framed with `JTB c₀ c₁` (`rf7`): from doom of a
good candidate (with `R`) to doom of "the sponge claims hold, the wiring's end claim holds, `acc_A`, `R`". -/
noncomputable def spongePhaseRB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec SPB.spongeBodyR
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ GoodPB i pB q ∧ R q) h)
      (fun s h ↦ (s.2.xpt.length = 21 ∧ s.2.ry.length = 21 ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ SPB.HoldsD s.1 q ∧
          PhB.WireEndB i.Ti i.pwA (i.pwB pB) pB s.2 (PhB.toPairBS q) ∧ PhB.AccOkA i.Ti i.acc ∧ R q) h) ∧
        JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.spongeRDoomB i.Ti i.pwA (i.pwB pB) i.acc pB hs Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)
      (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (SPB.spongeBodyR_noCommit h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.mono fun _ hq ↦ ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩⟩, hp.1⟩) (fun _ _ h ↦ h)
    Params17BS.eps25_le_εIB le_rfl le_rfl

/-- **The typed end on the candidates**, framed with `JTB c₀ c₁` (`rf7`): from doom of "the wiring's end claim holds,
`acc_A`, `R`" to doom of "the planes' bit claim and the typed stack claims hold, `R`". -/
noncomputable def typedEndPhaseB (c0 c1 : StackClaim6) (ro : Lvm6.Ride.RideOut) (hry : ro.ry.length = 21)
    (R : Stack → Prop) :
    Spec (PhB.typedEndB i.Ti i.pwA (i.pwB pB) i.acc pB ro)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.WireEndB i.Ti i.pwA (i.pwB pB) pB ro (PhB.toPairBS q) ∧ PhB.AccOkA i.Ti i.acc ∧ R q) h)
      (fun out h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ (PhB.wBitOf out).Holds 22 q ∧ (∀ c ∈ tyOf i out, c.Holds 22 q) ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedEndDoomB i.Ti i.pwA (i.pwB pB) i.acc pB hs ro hry Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append
      (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB ro h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (shape B's `doomChain`). -/
noncomputable def doomChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  (((spongePhaseRB i hs pB c0 c1 (fun _ ↦ True)).retInv
    (fun s ↦ ∀ c ∈ s.1.claims, c.Multiaffine 22) spongeBodyR_ma.ret).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.mono fun _ hq ↦ hq.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hsc : (∀ c ∈ s.1.claims, c.Multiaffine 22) ∧ s.2.ry.length = 21 then
  (((typedEndPhaseB i hs pB c0 c1 s.2 hsc.2 (fun q ↦ SPB.HoldsD s.1 q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.2.2.mono fun _ hq ↦ ⟨hq.2.2, hq.1, hq.2.1, trivial⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((phaseSpecB (ProgB.frobEndDoomB s.1.bit (PhB.wBitOf o)) (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) c0 c1
      (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q)).retInv
    (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.1.2, hq.2.1, hq.1.1, hq.2.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((Spec.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fin.Holds 22 q ∧ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q) h ∧
        JTB c0 c1 h) ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      (((ringSpecBH P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc.1 c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, (fun c hc' ↦ hst c (by simp [hc'])),
              fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc ⟨hp.2, hp.1.1.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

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

variable (i : ProgB.InstB) (pB : List E2)

open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`extChainG`'s twin). -/
noncomputable def extChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1) (ExtTB i c0 c1)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((extTBSpec SPB.spongeBodyR SPB.spongeBodyR_noCommit i c0 c1).retInv
    (fun s ↦ ∀ c ∈ s.1.claims, c.Multiaffine 22) spongeBodyR_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.1.claims, c.Multiaffine 22 then
  (((extTBSpec _ (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB s.2) i c0 c1).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((extTBSpec _ (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) i c0 c1).retInv
    (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((Spec.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 c1 h ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      (((ringSpecBHU P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0 c1) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After `p_B` and the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)
    (hpB : pB.length = phiVarsE) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtTB i c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomChainB i hs pB c0 c1 h0 h1).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainB i pB c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, pB, hpB, hg⟩⟩

open Classical in
/-- **The composed specification of the shape-B program** (SIB's core), any instance map with static facts. -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((e2ReadsSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h x hp ↦ by rw [VerifierProgram.commits_app, hp]; rfl) phiVarsE).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pB ↦
  if hpB : pB.length = phiVarsE then
    ((Lvm6.Subfield32.Deployed.commitSpecB.retInv
        (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
    if h0 : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
      (restSpecB (iB (hdrView P17B x)) hs pB hpB c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hpB hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
