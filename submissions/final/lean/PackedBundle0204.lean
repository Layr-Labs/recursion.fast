import PackedBundle0202
import Lvm6FSCert
import PackedBundle0200
import PackedBundle0116Part1
import PackedBundle0160
import Lvm6Ring
import PackedBundle0171Part1
import PackedBundle0172Part1
import PackedBundle0131Part1
import PackedBundle0137Part1
import Lvm6P17Memo
import PackedBundle0154
import PackedBundle0154Part1
import PackedBundle0149
import PackedBundle0123
import PackedBundle0179

section ScopeLvm6AsmSpec
-- New for lvm6 (WP ASM): the composed whole-program specification of `prog6` from the phase
-- specifications (season 1's sequential composition `Spec.bind`, frame `Spec.frame`), its
-- certificate (F1's `kcert6`, `sound6`) and the refinement of V1's executable front.



/-!
# The composed specification of `prog6`

BLUEPRINT v3 §5 (T2–T5, T7). The phases' specifications are WP S's frozen `Prop`s, taken as
hypotheses where a phase is still being proved:

* `Stmt.commitSpec6 I Φ.commit` (T3a: pinned, one commitment, `Tied c₀`), `Stmt.treeSpec Φ.tree`
  (T2), **`Stmt.spongeSpec6`** (new here: the sponge batch in the same `DoomSpec` shape, relation
  `SGood`), `Stmt.typedSpecE Φ.typed TGood` (T4, typed phases and mini-bus), `Stmt.ringSpec6 Φ.ring`
  (T4', list form), `Stmt.openSpec6 I Φ.whir` (T3), `Stmt.noCommit` of the tree, sponge, typed and
  ring programs, and `(I sh).L₀ ≤ sh.L₀` (`CAND-decision.md`).

**`spec6`**: from the empty history, `prog6 Φ sh vk x` accepts only on histories where some candidate
the pinned history binds satisfies the good relation `GoodAll` (`TreeOkAt ∧ SGood ∧ TGood` for the
header view), every group's escape at most `εI`, lead `0`. Proof (`CAND-decision.md` §4): after the
commitment, either a candidate is good already (`ExtAll` holds and is kept: `extSpec`), or none is:
then the doom transfers of tree → sponge → typed run on `cands`, framed with `JT c₀` (pinned, one
commitment, `Tied c₀`; kept by `noCommit`), `doomed_ball` moves doom to the list with claim 0,
`batchJ` runs the ring phase on `ball` (framed with pinned and the commitment count), and the
opening rejects from one commitment and doom over `ball` (`doomChain`).

**`spec6G`** (W2, RG): the same with `RG` in the postcondition, run in the `ExtAll` branch by
`extChainG`: the ring phase's unconditional batching fact (`ringSpecU`, from `Stmt.ringSpec6` at its
own count: the batched claim is multiaffine and, by claim 0 and `Tied c₀`, every list member
satisfying it is a candidate) and the opening's facts `GWc sh cl` for that claim
(`Stmt.openGoodC`); `SI6G`, `kcertAsmG`, `sound_asmG` with `Ext = ExtAll ∧ RG I GWc sh` (any shape `sh`).
**`SI6`** is `kcert6`'s hypothesis `SI` for `schemeOf prog6`; **`sound_asm`** is WP S's
`Open6.sound` from the phase statements, the extractor's obligations (`Ext6`, X2) and `ExtEq6`.
**`refines6_asm`**: V1's front `VS6` with the decision `F6 := replay prog6` refines
`schemeOf prog6` (`VS6_refines` and `replay_refines`), so `Stmt.refines6 (VSasm Φ) (prog6 Φ)`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped ENNReal NNReal

/-! ## A trivial specification -/

/-- Any program, doom everywhere, potential `0`: the specification that carries a framed
invariant and nothing else. -/
def specTriv {α : Type} (p : VerifierProgram α) {εmax : ℝ≥0∞} :
    Spec p (fun _ ↦ True) (fun _ _ ↦ True) εmax 0 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read _ _ _ _ := trivial
  grind _ _ _ := trivial
  commit _ _ _ _ _ := trivial
  sample _ _ := by simp
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := (hD trivial).elim
  retEnd _ _ hD := (hD trivial).elim
  retDoom _ _ _ := by simp
  post _ _ _ := trivial
  bound _ _ _ _ := by simp

/-! ## The new phase statement and the good relation -/

/-- **The sponge batch's doom transfer** (§6.3, same shape as `Stmt.treeSpec`): from the sponge
relation `SGood x` (CB's `SpongeClaims`/`OutRel` placed on the stack, CD) to its slice and stack
claims. -/
def Stmt.spongeSpec6 (spongeProg : Shape → Hdr → VerifierProgram TreeOut)
    (SGood : Hdr → Stack → Prop) : Prop :=
  ∀ sh x, DoomSpec (spongeProg sh x) (SGood x) (fun o q ↦ o.Holds sh.M q)

/-- **The good relation** of a header view: the tree relation for its root, the sponge's, the
typed phases'. -/
def GoodAll (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : Hdr) (q : Stack) : Prop :=
  TreeOkAt sh.logN q x.h ∧ SGood x q ∧ TGood x q

/-- **What an accepting history gives the extractor**: it is pinned and one of its candidates is
good for the header's view. -/
def ExtAll (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape)
    (x : List UInt8) (h : List Ev) : Prop :=
  (I sh).pinned h ∧ ∃ q ∈ (I sh).cands h, GoodAll SGood TGood sh (hdrView sh x) q

/-- **Claim 0 is multiaffine** (W1 F-3; WP MA's `commit6_ma`): every claim the commitment
returns (`RetAll`, WP MA's `Lvm6MultiaffBase`). -/
def Stmt.commitMA (commitProg : Shape → VerifierProgram StackClaim6) : Prop :=
  ∀ sh, RetAll (fun c0 : StackClaim6 ↦ c0.Multiaffine sh.M) (commitProg sh)

/-- **The tree's stack claims are multiaffine** (WP MA's `treeProgS6_ma`). -/
def Stmt.treeMA (treeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (treeProg sh x)

/-- **The sponge's stack claims are multiaffine** (WP MA, once SPH's sponge phase exists). -/
def Stmt.spongeMA (spongeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (spongeProg sh x)

/-- **The typed phases' stack claims are multiaffine** (WP MA's `typedPhase6_ma_at`). -/
def Stmt.typedMA (typedProg : Shape → Hdr → VerifierProgram (List StackClaim6)) : Prop :=
  ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (typedProg sh x)

/-- The phase statements `spec6` assembles (`CAND-decision.md`). -/
structure PhaseSpecs (Φ : Phases) (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) :
    Prop where
  commit : Stmt.commitSpec6 I Φ.commit
  tree : Stmt.treeSpec Φ.tree
  sponge : Stmt.spongeSpec6 Φ.sponge SGood
  typed : Stmt.typedSpecE Φ.typed TGood
  ring : Stmt.ringSpec6 Φ.ring
  opening : Stmt.openSpec6 I Φ.whir
  /-- The list bound of the opening's interface is the shape's. -/
  listL : ∀ sh, (I sh).L₀ ≤ sh.L₀
  /-- The phases between the commitment and the opening commit nothing (K1, CB, Y1/MB; RS's:
  `ringPhase6_noCommit`). -/
  ncTree : ∀ sh x, Stmt.noCommit (Φ.tree sh x)
  ncSponge : ∀ sh x, Stmt.noCommit (Φ.sponge sh x)
  ncTyped : ∀ sh x, Stmt.noCommit (Φ.typed sh x)
  ncRing : ∀ sh sl st, Stmt.noCommit (Φ.ring sh sl st)
  /-- The claims the phases return are multiaffine (W1 F-3, `ringSpec6`'s hypothesis; WP MA:
  `commit6_ma`, `treeProgS6_ma`, `typedPhase6_ma_at`; the sponge's waits for SPH). -/
  maCommit : Stmt.commitMA Φ.commit
  maTree : Stmt.treeMA Φ.tree
  maSponge : Stmt.spongeMA Φ.sponge
  maTyped : Stmt.typedMA Φ.typed

/-- The list `ringSpec6` receives is multiaffine when each phase's claims are (WP MA). -/
theorem stackedOf_ma {μ : ℕ} {c0 : StackClaim6} {t s : TreeOut} {ty : List StackClaim6}
    (h0 : c0.Multiaffine μ) (ht : ∀ c ∈ t.claims, c.Multiaffine μ)
    (hs : ∀ c ∈ s.claims, c.Multiaffine μ) (hty : ∀ c ∈ ty, c.Multiaffine μ) :
    ∀ c ∈ stackedOf c0 t s ty, c.Multiaffine μ := by
  intro c hc
  simp only [stackedOf, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | hc | hc | hc
  · exact h0
  · exact ht c hc
  · exact hs c hc
  · exact hty c hc

section Chain

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) (sh : Shape)

/-- What the commitment establishes and every later phase keeps: pinned, one commitment, `Tied c₀`. -/
def JT (I : Shape → OpeningIface) (sh : Shape) (c0 : StackClaim6) (h : List Ev) : Prop :=
  (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h

theorem jt_append {c0 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JT I sh c0 h₀) :
    JT I sh c0 (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    OpeningIface.Tied.append l h.1 h.2.2⟩

/-- A phase's doom transfer on the candidates, framed with `JT c₀`. -/
noncomputable def phaseSpec {α : Type} {p : VerifierProgram α} {Good : Stack → Prop}
    {Holds : α → Stack → Prop} (hD : DoomSpec p Good Holds) (hnc : Stmt.noCommit p)
    (c0 : StackClaim6) (R : Stack → Prop) :
    Spec p (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ Good q ∧ R q) h)
      (fun out h ↦ Doomed (I sh).cands (fun q ↦ Holds out q ∧ R q) h ∧ JT I sh c0 h) εI 0 0 :=
  ((hD (I sh).cands R (I sh).pinned (I sh).cands_append (I sh).pinned_sub).some.frame (JT I sh c0)
    (fun h₀ l hr hj ↦ jt_append sh (hnc h₀ l hr) hj)).mono (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- `batchJ`: the `J₀` check, then the ring phase on the list (at most two slice sets), framed with
the pin and the commitment count. -/
noncomputable def batchSpec (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) :
    Spec (batchJ Φ sh sl st)
      (fun h ↦ ((I sh).pinned h ∧ (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun cl h ↦ (cl.Multiaffine sh.M ∧ Doomed (I sh).ball (fun q ↦ cl.Holds sh.M q) h) ∧
        ((I sh).pinned h ∧ (commits h).length = 1)) εI 0 0 :=
  (Spec.require (c := sl.length + st.length ≤ sh.J₀) (Post := fun _ h ↦ (((I sh).pinned h ∧
      (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h) ∧
      sl.length + st.length ≤ sh.J₀) fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦
    if hc : sl.length + st.length ≤ sh.J₀ then
      ((H.ring sh sl st hsl hc hma (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).some.frame
        (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨(I sh).pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, H.ncRing sh sl st h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.1.2⟩, hp.1.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **No candidate good ⟹ rejection**: tree, sponge, typed phases on `cands`, `doomed_ball`,
`batchJ` and the opening on `ball`; each phase's claims are multiaffine (`Spec.retInv` with
`PhaseSpecs.ma*`), as `ringSpec6` and the opening ask. -/
noncomputable def doomChain (x : Hdr) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh x c0)
      (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ TreeOkAt sh.logN q x.h ∧
        SGood x q ∧ TGood x q) h) (fun b _ ↦ b = false) εI 0 0 :=
  ((phaseSpec sh (H.tree sh x) (H.ncTree sh x) c0 (fun q ↦ SGood x q ∧ TGood x q)).retInv
    (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (H.maTree sh x).ret).bind' fun t ↦
  if ht : ∀ c ∈ t.claims, c.Multiaffine sh.M then
  (((phaseSpec sh (H.sponge sh x) (H.ncSponge sh x) c0
    (fun q ↦ t.Holds sh.M q ∧ TGood x q)).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine sh.M) (H.maSponge sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2.1, hq.1, hq.2.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c ∈ s.claims, c.Multiaffine sh.M then
  (((phaseSpec sh (H.typed sh x) (H.ncTyped sh x) c0
    (fun q ↦ s.Holds sh.M q ∧ t.Holds sh.M q)).retInv
    (fun ty ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (H.maTyped sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c ∈ ty, c.Multiaffine sh.M then
  ((batchSpec H sh [t.slices, s.slices] (stackedOf c0 t s ty) (by simp)
      (stackedOf_ma h0 ht hs hty)).mono
    (fun _ hp ↦ ⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
      fun q hq ↦ by
      obtain ⟨hsl, hst⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsl
      simp only [stackedOf, List.mem_cons, List.mem_append, forall_eq_or_imp] at hst
      exact ⟨hst.1, fun c hc ↦ hst.2 c (Or.inr (Or.inr hc)), ⟨hsl.2, fun c hc ↦ hst.2 c (Or.inr
        (Or.inl hc))⟩, ⟨hsl.1, fun c hc ↦ hst.2 c (Or.inl hc)⟩⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  if hcl : cl.Multiaffine sh.M then
    (H.opening sh cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem extAll_append (x : List UInt8) (h₀ l : List Ev) (h : ExtAll I SGood TGood sh x h₀) :
    ExtAll I SGood TGood sh x (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1, by rw [(I sh).cands_append h₀ l h.1]; exact h.2⟩

/-- **A good candidate stays**: any program keeps `ExtAll`. -/
noncomputable def extSpec {α : Type} (p : VerifierProgram α) (x : List UInt8) :
    Spec p (ExtAll I SGood TGood sh x) (fun _ h ↦ ExtAll I SGood TGood sh x h) εI 0 0 :=
  ((specTriv p).frame (ExtAll I SGood TGood sh x) fun h₀ l _ h ↦ extAll_append sh x h₀ l h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

/-- The two cases after the commitment. -/
def casePre (A B : List Ev → Prop) : Bool → List Ev → Prop
  | true => A
  | false => B

/-- **After the commitment**: a good candidate already, or doom of the good relation. -/
noncomputable def restSpec (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtAll I SGood TGood sh x)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact (extSpec sh _ x).mono (fun _ h ↦ h) (fun _ _ h _ ↦ h) le_rfl le_rfl le_rfl
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, he⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification of `prog6`** (T2–T4' assembled into `kcert6`'s shape). -/
noncomputable def spec6 (vk : Digest) (x : List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtAll I SGood TGood sh x h)
      εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpec H sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The extractor's conjunct outside the doom (W2; X6b F-X6b-2/F-X6b-3)

The extractor (X5's `SFront6.goodL`) needs facts about the opening's challenges on every accepting
available log: every fold pair outside the MCA exceptional set of its word, the claim back through every
fold, the level transitions' agreement. An accepting available log runs the `ExtAll` branch of
`restSpec` (the doom branch rejects), where `extSpec` carried nothing about the opening. `spec6G` runs
the opening's unconditional specification there (`Stmt.openGood6`, no doom precondition), so `kcert6`'s
`Ext` is `ExtAll ∧ GW`. The doom branch and every group's escape are `spec6`'s. -/

/-- **T3 with the extractor's facts** (W1/W2): from one commitment, the opening accepts only on
histories where `GW sh` holds, each group's escape at most `εI`; no doom precondition. -/
def Stmt.openGood6 (GW : Shape → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GW sh h) εI 0 0)

/-- **T3 with the extractor's facts, indexed by the opening's claim** (RG): `Stmt.openGood6` whose
facts may name the claim `cl` the opening was run on, so the extractor can match them with the ring
phase's output. W1's `openGood_W1` proves it for `GWDc sh cl h` (`GWD` with the existential `cl`
replaced by the parameter: its proof's witness is already `cl`). -/
def Stmt.openGoodC (GWc : Shape → StackClaim6 → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWc sh cl h) εI 0 0)

/-- A claim-free `Stmt.openGood6` is a `Stmt.openGoodC`. -/
theorem Stmt.openGoodC_of {GW : Shape → List Ev → Prop}
    {whirProg : Shape → StackClaim6 → VerifierProgram Bool} (HG : Stmt.openGood6 GW whirProg) :
    Stmt.openGoodC (fun sh _ h ↦ GW sh h) whirProg := HG

/-! ### RG: the ring phase's unconditional batching fact (W1 F-W2-4) -/

open Classical in
/-- **The ring phase without doom** (RG's ring step; from `Stmt.ringSpec6` alone, same group, same
escape): on any history set `C` stable under `G` with at most `L₀` members, the batched claim is
multiaffine and every member of `C` that satisfies it satisfies every slice and stacked claim. Proof:
`Stmt.ringSpec6` at the members of `C` that fail some input claim (a subset, so stable and at most
`L₀`; doomed by definition). For `ringPhase6` the count is `ringSpec6_asm`'s: `card_bad6_le` per
member (`(|st| + 3)·|E2|^32` bad draws), `≤ εI` at `L₀` by `errG_le_εI`. -/
noncomputable def ringSpecU {ringProg : Shape → List SliceClaim → List StackClaim6 →
      VerifierProgram StackClaim6} (HR : Stmt.ringSpec6 ringProg) (sh : Shape) (sl : List SliceClaim)
    (st : List StackClaim6) (hsl : sl.length ≤ 2) (hc : sl.length + st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ringProg sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  (HR sh sl st hsl hc hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ ((∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ ((∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

/-- **RG for the deployed ring phase** (`ringPhase6`, §6.5 at v2.4): `ringSpecU` at
`ringSpec6_asm`. -/
noncomputable def ringPhase6U (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length ≤ 2) (hc : sl.length + st.length ≤ sh.J₀) (hma : ∀ c ∈ st, c.Multiaffine sh.M)
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ringPhase6 sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  ringSpecU ringSpec6_asm sh sl st hsl hc hma C G hC hcard

/-- **The batching tie**: every list member that satisfies `cl` is a candidate (with `Tied c₀`, from
claim 0 of the batch). -/
def BatchTie (I : Shape → OpeningIface) (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ (I sh).ball h, cl.Holds sh.M q → q ∈ (I sh).cands h

/-- **RG**: the opening ran on a multiaffine claim `cl` tied to the candidates, and its facts
`GWc sh cl` hold. -/
def RG (I : Shape → OpeningIface) (GWc : Shape → StackClaim6 → List Ev → Prop) (sh : Shape)
    (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine sh.M ∧ BatchTie I sh cl h ∧ GWc sh cl h

theorem batchTie_append {I : Shape → OpeningIface} {sh : Shape} {cl : StackClaim6} {h₀ : List Ev}
    (l : List Ev) (hp : (I sh).pinned h₀) (ht : BatchTie I sh cl h₀) : BatchTie I sh cl (h₀ ++ l) := by
  intro q hq hcl
  rw [(I sh).cands_append h₀ l hp]
  exact ht q (by rwa [(I sh).ball_append h₀ l hp] at hq) hcl

/-- What `descends` uses: a list member satisfying the opening's claim is the pinned candidate. -/
theorem RG.mem_cands {I : Shape → OpeningIface} {GWc : Shape → StackClaim6 → List Ev → Prop}
    {sh : Shape} {h : List Ev} (hr : RG I GWc sh h) :
    ∃ cl : StackClaim6, cl.Multiaffine sh.M ∧ GWc sh cl h ∧
      ∀ q ∈ (I sh).ball h, cl.Holds sh.M q → q ∈ (I sh).cands h :=
  let ⟨cl, hm, ht, hg⟩ := hr; ⟨cl, hm, hg, ht⟩

section ChainG

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
  (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape)

/-- The `ExtAll` branch's frame: a good candidate and one commitment. -/
def ExtC (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : List UInt8)
    (h : List Ev) : Prop :=
  ExtAll I SGood TGood sh x h ∧ (commits h).length = 1

theorem extC_append (x : List UInt8) {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtC I SGood TGood sh x h₀) : ExtC I SGood TGood sh x (h₀ ++ l) :=
  ⟨extAll_append sh x h₀ l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2⟩

/-- `ExtC` with claim 0 tied to the candidates (RG). -/
def ExtT (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : List UInt8)
    (c0 : StackClaim6) (h : List Ev) : Prop :=
  ExtC I SGood TGood sh x h ∧ (I sh).Tied sh.M c0 h

theorem extT_append (x : List UInt8) (c0 : StackClaim6) {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtT I SGood TGood sh x c0 h₀) : ExtT I SGood TGood sh x c0 (h₀ ++ l) :=
  ⟨extC_append sh x hl h.1, OpeningIface.Tied.append l h.1.1.1 h.2⟩

/-- A phase that commits nothing keeps `ExtT`. -/
noncomputable def extTSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (x : List UInt8)
    (c0 : StackClaim6) :
    Spec p (ExtT I SGood TGood sh x c0) (fun _ h ↦ ExtT I SGood TGood sh x c0 h) εI 0 0 :=
  ((specTriv p).frame (ExtT I SGood TGood sh x c0) fun h₀ l hr h ↦
    extT_append sh x c0 (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

open Classical in
/-- **The `ExtAll` branch with the opening's and the ring's facts**: the phases keep `ExtT` (their
claims multiaffine by `PhaseSpecs.ma*`), the ring phase runs `ringSpecU` on `ball` (claim 0 is the
head of the stack list, so with `Tied c₀` the batched claim is tied to `cands`), and the opening's
`Stmt.openGoodC` adds `GWc sh cl` for that same `cl`. -/
noncomputable def extChainG (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0) (ExtT I SGood TGood sh x c0)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((extTSpec sh (Φ.tree sh (hdrView sh x)) (H.ncTree sh _) x c0).retInv
    (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (H.maTree sh _).ret).bind' fun t ↦
  if ht : ∀ c ∈ t.claims, c.Multiaffine sh.M then
  (((extTSpec sh (Φ.sponge sh (hdrView sh x)) (H.ncSponge sh _) x c0).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine sh.M) (H.maSponge sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c ∈ s.claims, c.Multiaffine sh.M then
  (((extTSpec sh (Φ.typed sh (hdrView sh x)) (H.ncTyped sh _) x c0).retInv
    (fun ty ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (H.maTyped sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c ∈ ty, c.Multiaffine sh.M then
  ((Spec.require (c := [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
      (Post := fun _ h ↦ ExtT I SGood TGood sh x c0 h ∧
        [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀ then
      ((ringSpecU H.ring sh [t.slices, s.slices] (stackedOf c0 t s ty) (by simp) hc
          (stackedOf_ma h0 ht hs hty) (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).frame
        (ExtT I SGood TGood sh x c0) fun h₀ l hr hj ↦
          extT_append sh x c0 (H.ncRing sh _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  ((HG sh cl).some.frame
    (fun h ↦ ExtAll I SGood TGood sh x h ∧ cl.Multiaffine sh.M ∧ BatchTie I sh cl h)
    fun h₀ l _ h ↦ ⟨extAll_append sh x h₀ l h.1, h.2.1, batchTie_append l h.1.1 h.2.2⟩).mono
    (fun _ hp ↦ ⟨hp.2.1.2, hp.2.1.1, hp.1.1, fun q hq hcl ↦
      (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp [stackedOf]))⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **After the commitment, with the opening's and the ring's facts**: `restSpec`'s two cases, the
`ExtAll` one by `extChainG`. -/
noncomputable def restSpecG (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtT I SGood TGood sh x c0)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainG H HG sh x c0 h0
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, ⟨he, hp.2.1⟩, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification with the extractor's conjuncts**: `spec6` whose postcondition also
carries `RG` (the opening's claim multiaffine and tied to the candidates, the opening's facts `GWc`
for it), outside the doom precondition; escapes unchanged. -/
noncomputable def spec6G (vk : Digest) (x : List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpecG H HG sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG


/-! ## The certificate -/

theorem εI6_eq : ((εI6 : ℝ≥0) : ℝ≥0∞) = εI := by
  simp [εI6, εI, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv, ENNReal.inv_pow]

theorem zero_le_εI6 : (0 : ℝ≥0∞) ≤ (εI6 : ℝ≥0) := zero_le

/-- **`kcert6`'s hypothesis `SI`** for `schemeOf prog6`. -/
noncomputable def SI6 {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6 H sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 for the composed scheme**: `kcert6` on `schemeOf prog6` at a shape `sh` whose phases follow its
schedule (PORT17 W1: any shape; before, `P18`). -/
noncomputable def kcertAsm {Φ : Phases} {sh : Shape} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (hF : PhasesFollow Φ sh) (vk : Digest)
    (X : Ext6 (schemeOf (prog6 Φ) sh vk) R (ExtAll I SGood TGood sh)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6 H sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X

/-- **`Open6.sound` for `prog6`**: the phase statements, the schedule, the extractor's obligations
and `ExtEq6` give the certificate (F1's `sound6`). -/
theorem sound_asm {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : Phases} {sh : Shape}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (hF : PhasesFollow Φ sh)
    (X : ∀ vk, Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (ExtAll I SGood TGood sh))
    (hE : ∀ vk, ExtEq6 EX (kcertAsm H hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ ↦ ExtAll I SGood TGood sh) (fun vk ↦ SI6 H sh vk) zero_le_εI6
    (fun vk ↦ prog6_noGrind Φ hF vk) X hE

/-- **`kcert6`'s hypothesis `SI` with the extractor's conjuncts**: `Ext x h = ExtAll … ∧ RG I GWc sh h`. -/
noncomputable def SI6G {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
    (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6G H HG sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 with the extractor's conjuncts**: `kcert6` on `schemeOf prog6` at a shape `sh`, the extractor's
`Ext` being `ExtAll ∧ RG I GWc sh` (so `SFront6.goodL` may take `G x h := RG I GWc sh h`, which names the
opening's claim, its facts `GWc sh cl h` and its tie to the candidates). -/
noncomputable def kcertAsmG {Φ : Phases} {sh : Shape} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollow Φ sh)
    (vk : Digest)
    (X : Ext6 (schemeOf (prog6 Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6G H HG sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X

/-- **`Open6.sound` for `prog6` with the extractor's conjuncts** (`sound_asm` with
`Ext = ExtAll ∧ RG`). -/
theorem sound_asmG {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : Phases} {sh : Shape}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollow Φ sh)
    (X : ∀ vk, Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmG H HG hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)
    (fun vk ↦ SI6G H HG sh vk) zero_le_εI6 (fun vk ↦ prog6_noGrind Φ hF vk) X hE

/-! ## The executable front refines `schemeOf prog6` -/

/-- **V1's decision for `prog6`**: replay `prog6` on the transcript read off `π`. -/
def F6 (Φ : Phases) (sh : Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) : Bool :=
  V.replay (prog6 Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toV sh))))
    (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6`**: V1's front with the decision `F6`. -/
def VSasm (Φ : Phases) (sh : Shape) : SProg := fun vk c π ↦ V.VS6 (toV sh) (F6 Φ sh vk) vk c π

/-- **T7 `refines6` for `prog6`** (V1's `VS6_refines`, `replay_refines`). -/
theorem refines6_asm (Φ : Phases) : Stmt.refines6 (VSasm Φ) (prog6 Φ) := by
  intro sh vk L c π _ h
  rw [VSasm, V.VS6_refines (toV sh) vk (fun x acc ↦ V.replay (prog6 Φ sh vk x) acc.reverse)
    (F6 Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (toV sh) vk (prog6 Φ sh vk) L c π h

end Lvm6

end ScopeLvm6AsmSpec

section ScopeLvm6QCStmt
-- New for lvm6 (WP CC). The frozen statements of the child-verification circuit's opening family:
-- the node circuit's re-execution of the child's affine-fold WHIR opening (W1's programs `roundP`,
-- `roundsP`, `tailP`, `levelP` at `chalE2`) and of ring switching with the stacked-claim batch
-- (RS's `ringProg`, `stackClaim`, `ringWeight`), in CB's HAR form (`docs/lvm6/stages/CC-circuit.md`).








/-!
# CC's frozen statements

**Slots.** CB's event slots (`LEv`: a scalar, a word, a draw) do not cover the opening's other two
events, so CC adds them around CB's type (`OEv`): `.b l` is CB's slot `l` with CB's match `EvM`;
`.c ht wd` matches a commitment of that shape (the cap is absorbed into the chain buffer, the
committed word is not observed); `.o rows` matches an opening whose rows are trace lanes (`some a`)
or zero words (`none`, the 18 padding lanes of a level-0 row, FORMAT6 §5). `OEvMatch`, `PowLayO` and
`HarO` are CB's `EvMatch`, `PowLay` and `Har` over these slots (`Har` is `HarO` on `.b` slots:
`Lvm6QCRun.harO_map_b`).

**Geometry** (FORMAT6 v2.2.1 §4–§6.6, CB's lane conventions: the lane `a` is the current entry's
`buf`). A fold round `E(4)·G(g)·D(1)` takes 27 lanes. A bind `B` is a draw at `a` (next `buf` at
`a + 9`). A cap of `2^lv` nodes is `4·2^lv` lanes of `buf`. The openings of a level are entries of
the trace, not absorbed: opening `k`'s leaf word `j` is at `a − 4 + k·stride + j`, with
`stride = leafB/8 + 5 + 13·(ht − lv)` (leaf entry, then `ht − lv` node entries of 13 lanes); the next
`buf` is at `a + t·stride`. A row has `wd − leafB/8` zero words, then the leaf's words in leaf order
(level 0: `wd = 64`, 46 words; levels 1–4: `wd = 32`, 32 words, no padding).

**The statements** take the generator as an argument (CB's style; a proof never changes them):
`RoundHarStmt` (CC-1), `RoundsHarStmt` (CC-2), `TailHarStmt` (CC-3, the level interface: high part,
next cap, `B`, OOD group, `y`, query group, openings; the positions and the opened values are the
gadgets `posG`, `valsG` against the code facts' `pos` and the verifier's `vals`, `PosOK`, `ValsAt`),
`LevelHarStmt` (CC-4), `RingHarStmt` (CC-5, RS's one-map group), `RingPhaseHarStmt` (CC-5′, ASM's
`ringPhase6`: `B`, two maps, `λ₀`, the batched value), `RingValStmt` (CC-6, the batched
claim's value in RS's order, at most `J₀` claims), `RingTargetStmt` and `BatchValStmt` (CC-6a/b, the
same in any order), `RingWeightStmt` (CC-7, the ring claim's weight at a point).

Category: the programs, `Level`, `Claim` are frozen elsewhere (W1, RS, S); `OEv`, the layouts, the
`Rep`s, `PosOK`, `ValsAt` and the statements are Category A (specification of intent, CC).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

/-! ## Slots -/

/-- **An event slot of the opening family**: CB's slot, a commitment of `2^ht` rows of `wd` words,
or an opening whose rows are lanes (`some a`) or zero words (`none`). -/
inductive OEv where
  | b (l : LEv)
  | c (ht wd : ℕ)
  | o (rows : List (List (Option ℕ)))
  deriving DecidableEq, Repr

/-- The word of a row entry: the lane's word, or `0`. -/
def lw (M : Mem) : Option ℕ → K
  | none => 0
  | some a => lk M a

/-- The rows an opening slot reads. -/
def rowsOf (M : Mem) (rows : List (List (Option ℕ))) : List (List K) := rows.map (·.map (lw M))

/-- **One event matches its slot**: CB's match on `.b`; a commitment of the slot's shape; an opening
whose rows are the slot's words. -/
def OEvM (M : Mem) : OEv → Ev → Prop
  | .b l, e => EvM M l e
  | .c ht wd, .commit ht' wd' _ => ht' = ht ∧ wd' = wd
  | .o rows, .query rs => rs = rowsOf M rows
  | _, _ => False

/-- **The events match the slots**, one for one, in order. -/
def OEvMatch (M : Mem) (lay : List OEv) (evs : List Ev) : Prop := List.Forall₂ (OEvM M) lay evs

/-- **Every ground draw of the slots passes its grind** on its PoW lane. -/
def PowLayO (M : Mem) (lay : List OEv) : Prop :=
  ∀ a g, OEv.b (LEv.d a g) ∈ lay → kToNat (lk M (a + 2)) < 2 ^ (64 - g)

/-- **A HAR over the opening slots** (CB's `Har` with `OEv`). -/
def HarO {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List OEv)
    (Rep : Mem → α → β → Prop) : Prop :=
  ∀ (c : Ctx) (M : Mem), gate.val M = 1 → HsA c M g fun o ↦
    PowLayO M lay → ∀ evs, OEvMatch M lay evs → ∃ out, prog.after evs = some (.ret out) ∧ Rep M o out

/-! ## Geometry -/

/-- CB's slots as opening slots. -/
def bl (l : List LEv) : List OEv := l.map OEv.b

/-- The row width of commitment `i` (FORMAT6 Strike 2B): `32` at levels `0, 1`, `64` at level `2`. -/
def wdOf (i : ℕ) : ℕ := if i = 2 then 64 else 32

/-- The lanes of one opening in the trace: the leaf entry and `ht − lv` node entries. -/
def openStride (lev : Level) : ℕ := lev.leafB / 8 + 5 + 13 * (lev.ht - lev.lv)

/-- Opening `k`'s row (`b` = lane of the first opening's leaf word 0): `wd − leafB/8` zero
words, then the leaf's words. -/
def openRow (lev : Level) (wd b k : ℕ) : List (Option ℕ) :=
  List.replicate (wd - lev.leafB / 8) none ++
    (List.range (lev.leafB / 8)).map fun j ↦ some (b + k * (5 + lev.leafB / 8) + j)

/-- The rows of `t` openings. -/
def openRows (lev : Level) (wd b t : ℕ) : List (List (Option ℕ)) :=
  (List.range t).map (openRow lev wd b)

/-- **A fold round** from lane `a`: `E(4)`, `G(g)` (`α`), `D(1)` (`β`); 27 lanes. -/
def layRound (g a : ℕ) : List OEv := bl (layItems [.E 4, .G g, .D 1] a)

/-- `ℓ` fold rounds from lane `a`. -/
def layRounds (g : ℕ) : ℕ → ℕ → List OEv
  | 0, _ => []
  | ℓ + 1, a => layRound g a ++ layRounds g ℓ (a + 27)

/-- The lane after the tail's query group (the openings' cursor). -/
def tailOpenAt (nh ko kq lvN a : ℕ) : ℕ := a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 + 10 + 9 * (kq + 1)

/-- **The level interface** from lane `a` (FORMAT6 v2.2.1 §6.6, W1's `tailP` order): the high part
`E(nh)`, pre-cap bind `B`, the next cap (`2^lvN` nodes, commitment `(ht, wd)`), the bind `B`, the OOD group `G(gO)`
`D(ko)`, `E(1)` (`y`), the query group `G(gQ)` `D(kq + 1)`, the `t` openings of `lev` at width `wdI`. -/
def layTail (nh ko kq t : ℕ) (lev : Level) (wdI ht wd lvN gO gQ a : ℕ) : List OEv :=
  let a1 := a + 2 * nh
  let a2 := a1 + 9 + 4 * 2 ^ lvN
  bl (layItems [.E nh] a) ++ [.b (.d a1 0)] ++ [.c ht wd] ++ [.b (.d a2 0)] ++
    bl (layItems [.G gO, .D ko, .E 1, .G gQ, .D (kq + 1)] (a2 + 9)) ++
    [.o (openRows lev wdI (tailOpenAt nh ko kq lvN a - 4) t)]

/-- **The ring group** from lane `a`: `G(g)`, `D(16)` (RS's `ringProg`: `f`, `g`, `λ₀`). -/
def layRing (g a : ℕ) : List OEv := bl (layItems [.G g, .D 16] a)

/-- **The ring phase** (ASM's `ringPhase6`, FORMAT6 v2.4 §6.5) from lane `a`: the bind `B` (a draw at
`a`), then `G(g)`, `D(32)` (tree `f, g`, sponge `f, g`, `λ₀`). -/
def layRing6 (g a : ℕ) : List OEv := [.b (.d a 0)] ++ bl (layItems [.G g, .D 32] (a + 9))

/-! ## What the gadgets hand on -/

/-- A fold round's cells. -/
structure RndC where
  u₀ : C2
  w : C2
  c₀ : C2
  c₁ : C2
  α : C2
  β : C2

/-- The round's cells represent the program's round. -/
def RndRep (M : Mem) (o : RndC) (r : Whir.Rnd E2) : Prop :=
  ev2 M o.u₀ = r.u₀ ∧ ev2 M o.w = r.w ∧ ev2 M o.c₀ = r.c₀ ∧ ev2 M o.c₁ = r.c₁ ∧
    ev2 M o.α = r.α ∧ ev2 M o.β = r.β

/-- The rounds' cells represent the program's rounds. -/
def RndsRep (M : Mem) (o : List RndC) (rs : List (Whir.Rnd E2)) : Prop :=
  List.Forall₂ (RndRep M) o rs

/-- The level interface's cells: the high part, the OOD point, `y`, the positions (`K` cells whose
word's `u64` is the position, i.e. the domain point `K(p)`), `λ`, the opened values. -/
structure TailOutC where
  hi : List C2
  z : List C2
  y : C2
  ps : List Cell
  lam : C2
  c : List C2

/-- The positions a list of `K` cells holds. -/
def posOf (M : Mem) (ps : List Cell) : List ℕ := ps.map fun x ↦ kToNat (kv M x)

/-- The interface's cells represent the program's output. -/
def TailRep {ko t n : ℕ} (M : Mem) (o : TailOutC) (out : Whir.TailOut E2 ko t n) : Prop :=
  o.hi.map (ev2 M) = out.hi ∧ o.z.map (ev2 M) = List.ofFn out.z ∧ ev2 M o.y = out.y ∧
    posOf M o.ps = List.ofFn (fun k ↦ (out.ps k : ℕ)) ∧ ev2 M o.lam = out.lam ∧
    o.c.map (ev2 M) = List.ofFn out.c

/-- The level's cells represent the program's rounds and interface. -/
def LevelRep {ko t n : ℕ} (M : Mem) (o : List RndC × TailOutC)
    (out : List (Whir.Rnd E2) × Whir.TailOut E2 ko t n) : Prop :=
  RndsRep M o.1 out.1 ∧ TailRep M o.2 out.2

/-- The ring group's cells: `f`, `g`, `λ₀`. -/
structure RingC where
  f : List C2
  g : List C2
  lam : C2

/-- The ring group's cells represent the program's output. -/
def RingRep (M : Mem) (o : RingC) (out : List E2 × List E2 × E2) : Prop :=
  o.f.map (ev2 M) = out.1 ∧ o.g.map (ev2 M) = out.2.1 ∧ ev2 M o.lam = out.2.2

/-- The ring phase's cells: the tree and sponge maps, `λ₀`, the batched claim's value. -/
structure RingPhC where
  ft : List C2
  gt : List C2
  fs : List C2
  gs : List C2
  lam : C2
  val : C2

/-- The ring phase's cells represent its output: the claim is ASM's `claimOf6` at the cells' maps
and `λ₀` (so its weight is CC-7's at those cells), and the value cell is the claim's value. -/
def RingPhRep (sl : List SliceClaim) (st : List StackClaim6) (M : Mem) (o : RingPhC)
    (out : StackClaim6) : Prop :=
  out = claimOf6 sl st (((o.ft.map (ev2 M), o.gt.map (ev2 M)), (o.fs.map (ev2 M), o.gs.map (ev2 M))),
    ev2 M o.lam) ∧ ev2 M o.val = out.2

/-! ## The gadgets the level interface is built from -/

/-- **A position gadget** computes the code's positions from the draws' cells. -/
def PosOK {n t kq : ℕ} (pos : (Fin (kq + 1) → E2) → Fin t → Fin n)
    (G : (Fin (kq + 1) → C2) → Cell → BM (List Cell)) : Prop :=
  ∀ (c : Ctx) (M : Mem) (ds : Fin (kq + 1) → C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G ds gate) fun ps ↦ posOf M ps = List.ofFn fun k ↦ (pos (fun j ↦ ev2 M (ds j)) k : ℕ)

/-- **A value gadget at a memory** computes the verifier's values `vals` from the high part's
cells, the position cells and the opened rows. -/
def ValsAt {n t : ℕ} (c : Ctx) (M : Mem)
    (vals : List E2 → (Fin t → Fin n) → List (List K) → Fin t → E2)
    (G : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) : Prop :=
  ∀ (hi : List C2) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell), gate.val M = 1 →
    HsA c M (G hi ps rows gate) fun cs ↦ ∀ p : Fin t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        cs.map (ev2 M) = List.ofFn (vals (hi.map (ev2 M)) p (rowsOf M rows))

/-- **CC-3a, the deployed position gadget** (statement, W1's `posE2`, FORMAT6 §5): `G h c kq t`
computes the `t` positions (`c` digits of `h` bits per draw, `c·h ≤ 128`) of the `kq + 1` draws as
`K` cells holding `K(p)`. Correction (CC, before any proof): `h ≤ 64` added, since a `K` cell
holds at most 64 bits (deployed `h ≤ 21`); without it the statement is false at `c = 1, h > 64`. -/
def PosE2Stmt (G : ℕ → ℕ → (kq : ℕ) → ℕ → (Fin (kq + 1) → C2) → Cell → BM (List Cell)) : Prop :=
  ∀ (h c kq t : ℕ) (hc : 0 < c) (ht : t ≤ (kq + 1) * c), c * h ≤ 128 → h ≤ 64 →
    PosOK (Whir.posE2 h c (kq + 1) t hc ht) (G h c kq t)

/-- **CC-3b, the deployed value gadget** (statement, W1's `valsE`): `G z h ℓ κ rc` computes a mid
level's opened values (each row folded by the rounds the cells `rc` represent, minus the high part
at `K(p)`). -/
def ValsEStmt (G : Bool → ℕ → ℕ → ℕ → List RndC → List C2 → List Cell → List (List (Option ℕ)) →
    Cell → BM (List C2)) : Prop :=
  ∀ (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
      ValsAt (t := t) c M (Whir.valsE z h ℓ κ hh rs) (G z h ℓ κ rc)

/-! ## The frozen HAR statements -/

/-- **CC-1, a fold round** (statement): `G g a gate` re-executes W1's `roundP chalE2 g`. -/
def RoundHarStmt (G : ℕ → ℕ → Cell → BM RndC) : Prop :=
  ∀ g, g ≤ 64 → ∀ (a : ℕ) (gate : Cell),
    HarO gate (G g a gate) (Whir.roundP Whir.chalE2 g) (layRound g a) RndRep

/-- **CC-2, a level's fold rounds** (statement): `G g ℓ a gate` re-executes `roundsP chalE2 g ℓ`. -/
def RoundsHarStmt (G : ℕ → ℕ → ℕ → Cell → BM (List RndC)) : Prop :=
  ∀ g, g ≤ 64 → ∀ (ℓ a : ℕ) (gate : Cell),
    HarO gate (G g ℓ a gate) (Whir.roundsP Whir.chalE2 g ℓ) (layRounds g ℓ a) RndsRep

/-- **CC-3, the level interface** (statement): for the code facts `L`, the verifier's values
`vals`, a position gadget and a value gadget that meet `PosOK`, `ValsAt`, the generator
`G posG valsG lev wdI lvN gO gQ a gate` re-executes `tailP L chalE2 ht wd i gO gQ vals` on
`layTail`. -/
def TailHarStmt {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m')
    (G : ((Fin (L.kq + 1) → C2) → Cell → BM (List Cell)) →
      (List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) →
      Level → ℕ → ℕ → ℕ → Cell → BM TailOutC) : Prop :=
  ∀ (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) posG valsG,
    PosOK L.pos posG → (∀ c M, ValsAt c M vals valsG) →
    ∀ (ht wd i gO gQ : ℕ), gO ≤ 64 → gQ ≤ 64 → ∀ (lev : Level) (wdI lvN a : ℕ) (gate : Cell),
      HarO gate (G posG valsG lev wdI lvN a gate) (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals)
        (layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ a) TailRep

/-- **CC-4, one level with a next one** (statement): `ℓ` fold rounds, then the interface, whose
value gadget may read the rounds' cells (`valsG rc` meets `ValsAt` for `vals rs` whenever the
cells `rc` represent the rounds `rs`). -/
def LevelHarStmt {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m')
    (G : ((Fin (L.kq + 1) → C2) → Cell → BM (List Cell)) →
      (List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) →
      ℕ → ℕ → Level → ℕ → ℕ → ℕ → Cell → BM (List RndC × TailOutC)) : Prop :=
  ∀ (vals : List (Whir.Rnd E2) → List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    posG valsG, PosOK L.pos posG →
    (∀ c M rc rs, RndsRep M rc rs → ValsAt c M (vals rs) (valsG rc)) →
    ∀ (g ht wd i gO gQ ℓ : ℕ), g ≤ 64 → gO ≤ 64 → gQ ≤ 64 →
    ∀ (lev : Level) (wdI lvN a : ℕ) (gate : Cell),
      HarO gate (G posG valsG g ℓ lev wdI lvN a gate)
        (Whir.levelP Whir.chalE2 L g gO gQ ht wd i ℓ vals)
        (layRounds g ℓ a ++ layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ (a + 27 * ℓ))
        LevelRep

/-- **CC-5, the ring group** (statement): `G g a gate` re-executes RS's `ringProg g`. -/
def RingHarStmt (G : ℕ → ℕ → Cell → BM RingC) : Prop :=
  ∀ g, g ≤ 64 → ∀ (a : ℕ) (gate : Cell),
    HarO gate (G g a gate) (Ring.ringProg g) (layRing g a) RingRep

/-- **CC-5′, the ring phase of `prog6`** (statement; replaces CC-5 in the node): for the static
condition `ringOK` and at most `J₀` claims, `G g svT svS vs a gate` re-executes ASM's
`ringPhase6 sh sl st` on `layRing6`, whenever the cells `svT`, `svS` hold the two slice claims' values
and `vs` the stack claims' values. -/
def RingPhaseHarStmt (G : ℕ → List C2 → List C2 → List C2 → ℕ → Cell → BM RingPhC) : Prop :=
  ∀ (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6), ringOK sh sl →
    st.length + 2 ≤ sh.J₀ → ∀ (svT svS vs : List C2) (a : ℕ) (gate : Cell),
      HarO gate (G sh.gRing svT svS vs a gate) (ringPhase6 sh sl st) (layRing6 sh.gRing a)
        fun M o out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep sl st M o out

/-- **CC-6, the batched claim's value** (statement, FORMAT6 §6.5): from the cells of the slice
values `sv`, the ring maps `f`, `g`, `λ₀` and the values `vs` of the other stack claims, with at
most `J₀` claims in all (`V_S` rejects more; S's `ringSpec6` bound), the output cell is the value of
RS's `stackClaim` (`ring_target` first, then the claims, by the powers of `λ₀`). -/
def RingValStmt (G : List C2 → List C2 → List C2 → C2 → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (sv f g : List C2) (lam : C2) (vs : List C2) (gate : Cell),
    gate.val M = 1 → vs.length + 1 ≤ P18.J₀ →
    HsA c M (G sv f g lam vs gate) fun o ↦ ∀ (μ : ℕ) (r off : List E2) (cs : List Ring.Claim),
      cs.map (·.2) = vs.map (ev2 M) →
        ev2 M o = (Ring.stackClaim μ r (sv.map (ev2 M)) off cs
          (f.map (ev2 M), g.map (ev2 M), ev2 M lam)).2

/-- **CC-6a, `ring_target`** (statement): the output cell is `ring_target(s, f, g)` at `GEN`. With
CC-6b it builds the batch in whatever order the schedule lays the claims (FORMAT6 §6.5 puts the OOD
claim at index 0, the tree ring claim at 1, the sponge's at 15; RS's `stackClaim`, CC-6, puts the
ring claim first). -/
def RingTargetStmt (G : List C2 → List C2 → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (sv f g : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G sv f g gate) fun o ↦
      ev2 M o = Ring.ringTarget Ring.genE2 (sv.map (ev2 M)) (f.map (ev2 M)) (g.map (ev2 M))

/-- **CC-6b, the batch of claim values** (statement): at most `J₀` values, the output cell is
`Σ_k λ^k v_k` (`verify_stacked_opening`'s `dotF (powers(λ, n)) v`). -/
def BatchValStmt (G : C2 → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (lam : C2) (vs : List C2) (gate : Cell), gate.val M = 1 →
    vs.length ≤ P18.J₀ →
    HsA c M (G lam vs gate) fun o ↦ ev2 M o = dotF (powersF (ev2 M lam) vs.length) (vs.map (ev2 M))

/-- **CC-7, the ring claim's weight at a point** (statement): `ring_weight(r, r', c(f, g))`. -/
def RingWeightStmt (G : List C2 → List C2 → List C2 → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (r r' f g : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G r r' f g gate) fun o ↦
      ev2 M o = Ring.ringWeight (r.map (ev2 M)) (r'.map (ev2 M))
        (Ring.ringCoefficients (f.map (ev2 M)) (g.map (ev2 M)))

end Lvm6.QC

end ScopeLvm6QCStmt

section ScopeLvm6VTwR
-- New for lvm6 (WP-V1b): fast claims as closures in the word field (`FClaim`, decoded through `ofE2`), and the
-- fast twin of ASM's ring phase (`ringPhase6`, FORMAT6 v2.4 §6.5: the bind, a nonce, 33 draws with the proof of work on
-- the first, the two ring claims placed at indices 1 and 15, the batch by `λ₀`).



/-!
# Fast twins: stack claims and the ring phase

* `FClaim` (`f : List FE2 → FE2`, `v`), `FClaim.dec` (`x ↦ toE2 (f (x.map ofE2))`); point claims `pcF`
  (`pcF_dec`), the batch `batchF` (`batchF_dec`), `placeRingF` (`placeRingF_dec`).
* `SliceF`, `ringOfF` (`ringOfF_dec`: RS's `toE2_ringTarget`, `toE2_ringWeight`, `toE2_ringCoefficients`).
* **`fRingPhase6`**, **`tw_ringPhase6`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring

/-! ## Fast stack claims -/

/-- A stack claim in the word field: its weight as a function, its value. -/
structure FClaim where
  f : List FE2 → FE2
  v : FE2

/-- Its value in `E2`. -/
def FClaim.dec (c : FClaim) : StackClaim6 := (fun x => FE2.toE2 (c.f (x.map FE2.ofE2)), FE2.toE2 c.v)

theorem map_toE2_ofE2 (x : List E2) : (x.map FE2.ofE2).map FE2.toE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.toE2_ofE2 y) x

/-- `eqPt` in the word field. -/
def eqPtF (a b : List FE2) : FE2 := (List.zipWith (fun r t => r * t + (1 + r) * (1 + t)) a b).prod

theorem toE2_eqPtF (a b : List FE2) : FE2.toE2 (eqPtF a b) = eqPt (a.map FE2.toE2) (b.map FE2.toE2) := by
  unfold eqPtF eqPt
  rw [← coe_tE, map_list_prod, List.map_zipWith, List.zipWith_map]
  simp only [map_add, map_mul, map_one]

/-- A point claim `(eq(p, ·), v)`. -/
def pcF (c : List FE2 × FE2) : FClaim := ⟨fun x => eqPtF c.1 x, c.2⟩

theorem pcF_dec (c : List FE2 × FE2) : (pcF c).dec = pcDec c := by
  simp only [FClaim.dec, pcF, pcDec, toE2_eqPtF, map_toE2_ofE2]

/-- The batch by `λ` (RS's `batch`). -/
def batchF (lam : FE2) (cs : List FClaim) : FClaim :=
  ⟨fun x => dotF (powersF lam cs.length) (cs.map fun c => c.f x), dotF (powersF lam cs.length) (cs.map (·.v))⟩

theorem batchF_dec (lam : FE2) (cs : List FClaim) : (batchF lam cs).dec = batch (FE2.toE2 lam) (cs.map FClaim.dec) := by
  simp only [FClaim.dec, batchF, batch, List.length_map, ← coe_tE, map_dotF, map_powersF, List.map_map,
    Function.comp_def]

/-- `placeRing` on fast claims. -/
def placeRingF (rt rs : FClaim) (st : List FClaim) : List FClaim :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

theorem placeRingF_dec (rt rs : FClaim) (st : List FClaim) :
    (placeRingF rt rs st).map FClaim.dec = placeRing rt.dec rs.dec (st.map FClaim.dec) := by
  simp only [placeRingF, placeRing, List.map_append, List.map_cons, List.map_take, List.map_drop]

/-! ## Ring claims -/

/-- A slice claim in the word field. -/
structure SliceF where
  pt : List FE2
  s : List FE2

/-- Its value in `E2`. -/
def SliceF.dec (c : SliceF) : SliceClaim := ⟨c.pt.map FE2.toE2, fun z => (c.s.map FE2.toE2).getD z 0⟩

theorem map_foldl_mul {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (l : List F) (acc : F) :
    φ (l.foldl (· * ·) acc) = (l.map φ).foldl (· * ·) (φ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, map_mul]

theorem map_eqEvalF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (a b : List F) :
    φ (eqEvalF a b) = eqEvalF (a.map φ) (b.map φ) := by
  unfold eqEvalF
  rw [map_foldl_mul, map_one, List.map_zipWith, List.zipWith_map]
  simp only [map_add, map_one]

/-- RS's ring claim of a slice claim (`μ = |pt|`, no selector), in the word field. -/
def ringOfF (c : SliceF) (f g : List FE2) : FClaim :=
  ⟨fun x => eqEvalF [] (x.drop c.pt.length) * ringWeight c.pt (x.take c.pt.length) (ringCoefficients f g),
    ringTarget (FE2.ofK FK.x) (List.ofFn fun z : Fin 64 => c.s.getD z 0) f g⟩

theorem ringOfF_dec (c : SliceF) (f g : List FE2) :
    (ringOfF c f g).dec = ringOf c.dec (f.map FE2.toE2) (g.map FE2.toE2) := by
  simp only [FClaim.dec, ringOfF, ringOf, ringClaim, SliceF.dec, List.length_map]
  congr 1
  · funext x
    rw [toE2_mul', toE2_ringWeight, ← toE2_ringCoefficients]
    simp only [eqEvalF, List.zipWith_nil_left, List.foldl_nil, toE2_one', List.map_take, map_toE2_ofE2]
  · rw [toE2_ringTarget, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun z => ?_)
    simp only [Function.comp_apply, toE2_getD]

/-! ## The ring phase -/

/-- The `i`-th answer's challenge in `FE2` (`0` past the end). -/
@[inline] def ansAt (as : List Digest) (i : ℕ) : FE2 :=
  match as[i]? with
  | some a => fe2OfAns a
  | none => 0

theorem decAns (as : List Digest) (i : ℕ) : FE2.toE2 (ansAt as i) = e2OfE ((as.map chalOf).getD i 0) := by
  unfold ansAt
  cases hi : as[i]? with
  | none =>
    have : (as.map chalOf)[i]? = none := by simp [hi]
    rw [List.getD_eq_getElem?_getD, this, Option.getD_none]
    show FE2.toE2 0 = e2OfE 0
    rw [toE2_zero']
    simp [e2OfE]
    rfl
  | some a =>
    have : (as.map chalOf)[i]? = some (chalOf a) := by simp [hi]
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some, e2OfE_chal]

/-- `ringOut6` on the answers. -/
def ringOut6F (as : List Digest) : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2 :=
  ((((as.take 8).map fe2OfAns, ((as.drop 8).take 8).map fe2OfAns),
    (((as.drop 16).take 8).map fe2OfAns, ((as.drop 24).take 8).map fe2OfAns)), ansAt as 32)

/-- The batched claim of the challenges. -/
def claimOf6F (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (placeRingF (ringOfF (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfF (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)

theorem sliceDec_default : SliceF.dec ⟨[], []⟩ = (⟨[], 0⟩ : SliceClaim) := by
  simp only [SliceF.dec, List.map_nil, List.getD_nil]
  rfl

theorem sl_getD (sl : List SliceF) (i : ℕ) : (sl.map SliceF.dec).getD i ⟨[], 0⟩ = (sl.getD i ⟨[], []⟩).dec := by
  rw [← sliceDec_default, List.getD_map]

theorem map_fe2OfAns (as : List Digest) : (as.map fe2OfAns).map FE2.toE2 = (as.map chalOf).map e2OfE := by
  simp only [List.map_map, Function.comp_def, e2OfE_chal]

theorem claimOf6F_dec (sl : List SliceF) (st : List FClaim) (as : List Digest) :
    (claimOf6F sl st (ringOut6F as)).dec = claimOf6 (sl.map SliceF.dec) (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOf6F, claimOf6, batchF_dec, placeRingF_dec, ringOfF_dec, sl_getD, ringOut6F, ringOut6, decAns,
    map_fe2OfAns, List.map_take, List.map_drop]

/-- The proof of work of the first draw. -/
def powHead (g : ℕ) : List Digest → Bool
  | a :: _ => pw g (answerBits a)
  | [] => decide (LeanVM.Protocol.Verifier.powOK g 0)

theorem powHead_iff (g : ℕ) (as : List Digest) :
    LeanVM.Protocol.Verifier.powOK g ((as.map chalOf).headD 0) ↔ powHead g as = true := by
  cases as with
  | nil => simp [powHead]
  | cons a as => exact powOK_iff g a

/-- **Fast `ringPhase6 sh`.** -/
def fRingPhase6 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOf6F sl st (ringOut6F as)))

theorem tw_ringPhase6 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ringPhase6 sh (sl.map SliceF.dec) (st.map FClaim.dec)) (fRingPhase6 sh sl st) := by
  unfold ringPhase6
  refine tw_guard _ _ ?_ ?_
  · simp only [ringOK, decide_eq_true_iff, List.forall_mem_map, SliceF.dec, List.length_map]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ringBody
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff _ as) (tw_pure (claimOf6F_dec sl st as)) π tr

end Lvm6.V

end ScopeLvm6VTwR

section ScopeLvm6QKFollow
-- New for lvm6 (WP CB). CB's programs against FORMAT6's schedule: the tree batch, the sponge caller
-- (with its core) and the sponge link commit nothing (`Stmt.noCommit`, CAND-decision), and the sponge
-- caller, core and link follow their part of `sched6` (ASM's `Follows`, ops by V1's walk).



/-!
# CB's programs: no commitment, and the schedule

* **`FollowsQ Q p os`**: ASM's `Follows` with a postcondition on the returned values (the sponge's
  layers need the claim's point length). `FollowsQ.follows`, `FollowsQ.bind`.
* Primitives against `opsOf L` of their items: `e2Reads`, `e2Sample`, `e2Samples`, `dDraws`,
  `gPoint`, the plain sumcheck (`rep R (rnd (count−1) g)`), the pack rounds, `layer6`, `layers6`,
  `kHead6`, `spongeEnd6`.
* **`spCaller6_follows`**: `Follows (spCaller6 h) (opsOf L (spItems h))` (`h ≥ 4`);
  **`ksLink_follows`**: `Follows (ksLinkProgE2 hk xl rows) (opsOf L (linkItems hk))`.
* **`treeProg_follows`**: `Follows (treeProg κ) (opsOf L (treeItems κ))` (`κ ≥ 4`).
* **`treeProg_noCommit`**, **`spCaller6_noCommit`**, **`ksLink_noCommit`**: `Stmt.noCommit`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)

variable {α β : Type}

/-! ## `Follows` with a postcondition -/

/-- **`p` follows `os`, and every value it returns satisfies `Q`.** -/
def FollowsQ (Q : α → Prop) : VerifierProgram α → List Op → Prop
  | .ret a, os => os = [] ∧ Q a
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, FollowsQ Q (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, FollowsQ Q (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ FollowsQ Q k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, FollowsQ Q (k r) os.tail

theorem FollowsQ.follows {Q : α → Prop} :
    ∀ {p : VerifierProgram α} {os : List Op}, FollowsQ Q p os → Follows p os
  | .ret _, _, h => h.1
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => ⟨h.1, fun x ↦ (h.2 x).follows⟩
  | .sample _, _, h => ⟨h.1, fun c ↦ (h.2 c).follows⟩
  | .commit _ _ _, _, h => ⟨h.1, h.2.follows⟩
  | .query _ _ _, _, h => ⟨h.1, fun r ↦ (h.2 r).follows⟩

theorem FollowsQ.bind {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o₁ o₂ : List Op} (hp : FollowsQ P p o₁) (hf : ∀ a, P a → FollowsQ Q (f a) o₂) :
    FollowsQ Q (p >>= f) (o₁ ++ o₂) := by
  induction p generalizing o₁ with
  | ret a =>
    obtain ⟨h, ha⟩ := hp
    subst h
    exact hf a ha
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun r ↦ ih r (h2 r)⟩

theorem FollowsQ.congr {Q : α → Prop} {p : VerifierProgram α} {os os' : List Op} (h : os = os')
    (hp : FollowsQ Q p os) : FollowsQ Q p os' := h ▸ hp

/-- A last step that returns. -/
theorem FollowsQ.bind_ret {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {g : α → β} {o : List Op}
    (hp : FollowsQ P p o) (hg : ∀ a, P a → Q (g a)) : FollowsQ Q (p >>= fun a ↦ pure (g a)) o :=
  (FollowsQ.bind (f := fun a ↦ pure (g a)) (o₂ := []) hp fun a ha ↦
    (⟨rfl, hg a ha⟩ : FollowsQ Q (pure (g a)) [])).congr (List.append_nil o)

/-- A last step with no operations. -/
theorem FollowsQ.bind_nil {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o : List Op} (hp : FollowsQ P p o) (hf : ∀ a, P a → FollowsQ Q (f a) []) : FollowsQ Q (p >>= f) o :=
  (FollowsQ.bind hp hf).congr (List.append_nil o)

theorem fq_require (c : Prop) [Decidable c] : FollowsQ (fun _ ↦ True) (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require
  split
  · exact ⟨rfl, trivial⟩
  · trivial

/-- A check, then a value. -/
theorem fq_req_ret {Q : β → Prop} (c : Prop) [Decidable c] {a : β} (h : Q a) :
    FollowsQ Q (VerifierProgram.require c >>= fun _ ↦ pure a) [] :=
  FollowsQ.bind (o₁ := []) (o₂ := []) (fq_require c) fun _ _ ↦ (⟨rfl, h⟩ : FollowsQ Q (pure a) [])

theorem fq_readScalar : FollowsQ (fun _ ↦ True) VerifierProgram.readScalar [.rd] := ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

theorem fq_sample : FollowsQ (fun _ ↦ True) VerifierProgram.sampleChallenge [.smp] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

/-! ## The primitives -/

variable (L : List V.Lev)

theorem ops_E (n : ℕ) : opsOf L [.E n] = List.replicate n .rd := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_rd]
  simp [Lvm6.PO]

theorem ops_D (n : ℕ) : opsOf L [.D n] = List.replicate n .smp := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_draw]
  simp [Lvm6.PO]

theorem ops_G (g : ℕ) : opsOf L [.G g] = [.rd, .smp] := rfl

theorem ops_rep (x : List Item) : ∀ m, opsOf L (rep m x) = (List.replicate m (opsOf L x)).flatten
  | 0 => rfl
  | m + 1 => by
    rw [show rep (m + 1) x = x ++ rep m x from rfl, opsOf_append, ops_rep x m]
    rfl

theorem fq_e2Read : FollowsQ (fun _ ↦ True) e2Read [.rd] := by
  unfold e2Read
  exact fq_readScalar.bind_ret fun _ _ ↦ trivial

theorem fq_e2Reads : ∀ n, FollowsQ (fun l : List E2 ↦ l.length = n) (e2Reads n) (opsOf L [.E n])
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [ops_E, List.replicate_succ]
    exact FollowsQ.bind (o₁ := [.rd]) fq_e2Read fun _ _ ↦
      ((fq_e2Reads n).congr (ops_E L n)).bind_ret fun _ h ↦ by simp [h]

theorem fq_e2Sample (g : ℕ) (g' : ℕ) : FollowsQ (fun _ ↦ True) (e2Sample g) (opsOf L [.G g']) := by
  unfold e2Sample
  exact FollowsQ.bind (o₁ := [.rd]) (o₂ := [.smp]) fq_readScalar fun _ _ ↦
    FollowsQ.bind (o₁ := [.smp]) (o₂ := []) fq_sample fun _ _ ↦ fq_req_ret _ trivial

theorem fq_e2Samples (g g' : ℕ) : ∀ n,
    FollowsQ (fun l : List E2 ↦ l.length = n) (e2Samples g n) (opsOf L (rep n [.G g']))
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [show rep (n + 1) [V.Item.G g'] = [.G g'] ++ rep n [.G g'] from rfl, opsOf_append]
    exact FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_e2Samples g g' n).bind_ret fun _ h ↦ by simp [h]

theorem fq_dDraw : FollowsQ (fun _ ↦ True) dDraw [.smp] := by
  unfold dDraw
  exact fq_sample.bind_ret fun _ _ ↦ trivial

theorem fq_dDraws : ∀ n, FollowsQ (fun l : List E2 ↦ l.length = n) (dDraws n) (opsOf L [.D n])
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [ops_D, List.replicate_succ]
    exact FollowsQ.bind (o₁ := [.smp]) fq_dDraw fun _ _ ↦
      ((fq_dDraws n).congr (ops_D L n)).bind_ret fun _ h ↦ by simp [h]

theorem fq_gPoint (g g' n : ℕ) :
    FollowsQ (fun l : List E2 ↦ l.length = n + 1) (gPoint g n) (opsOf L [.G g', .D n]) := by
  rw [show [V.Item.G g', .D n] = [.G g'] ++ [.D n] from rfl, opsOf_append]
  exact FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_dDraws L n).bind_ret fun _ h ↦ by simp [h]

/-- A plain round's message (`count − 1` scalars). -/
theorem fq_roundNone (count : ℕ) (hc : 2 ≤ count) (claim : E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 count claim none) (opsOf L [.E (count - 1)]) := by
  rw [ops_E, show count - 1 = (count - 2) + 1 by omega, List.replicate_succ]
  exact FollowsQ.bind (o₁ := [.rd]) fq_e2Read fun _ _ ↦
    ((fq_e2Reads L (count - 2)).congr (ops_E L _)).bind_ret fun _ _ ↦ trivial

/-- **The plain sumcheck**: `R` rounds `R(count − 1, ·)`. -/
theorem fq_sumcheck (g g' count : ℕ) (hc : 2 ≤ count) : ∀ (R : ℕ) (claim : E2),
    FollowsQ (fun res : List E2 × E2 ↦ res.1.length = R) (sumcheckE2 g claim count (List.replicate R none))
      (opsOf L (rep R (rnd (count - 1) g')))
  | 0, _ => ⟨rfl, rfl⟩
  | R + 1, claim => by
    rw [show rep (R + 1) (rnd (count - 1) g') = [.E (count - 1)] ++ ([.G g'] ++ rep R (rnd (count - 1) g'))
      from rfl, opsOf_append, opsOf_append]
    exact FollowsQ.bind (fq_roundNone L count hc claim) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦
      (fq_sumcheck g g' count hc R _).bind_ret fun _ h ↦ by simp [h]

/-- **The pack rounds**: one `R(2, ·)` a coordinate. -/
theorem fq_pack (g g' : ℕ) : ∀ (rs : List E2) (value : E2),
    FollowsQ (fun res : E2 × List E2 ↦ res.2.length = rs.length) (packRoundsN g rs value)
      (opsOf L (rep rs.length (rnd 2 g')))
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, value => by
    rw [List.length_cons, show rep (rs.length + 1) (rnd 2 g') = [.E 2] ++ ([.G g'] ++ rep rs.length (rnd 2 g'))
      from rfl, opsOf_append, opsOf_append]
    refine FollowsQ.bind (?_ : FollowsQ (fun _ ↦ True) (roundPolyE2 3 value (some r)) _) fun _ _ ↦
      FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_pack g g' rs _).bind_ret fun _ h ↦ by simp [h]
    exact (fq_e2Reads L 2).bind_ret fun _ _ ↦ trivial

theorem layer_items (κ : ℕ) : P18.layerTape κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])))) := by
  simp only [Lvm6.Shape.layerTape, List.append_assoc]
  rfl

/-- **One zero-midstate `16:1` RMFE layer** follows `P18.layerTape κ` on a claim whose point has `κ − 4` coords. -/
theorem fq_layer6 (κ step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = κ - 4) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 4) (layer6 κ step cl) (opsOf L (P18.layerTape κ)) := by
  rw [layer_items]
  simp only [opsOf_append]
  unfold layer6 layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

/-- **The layers** `steps`. -/
theorem fq_layers6 (κ : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = κ - 4 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 4) (layers6 κ steps cl)
      (opsOf L (rep steps.length (P18.layerTape κ)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (P18.layerTape κ) =
        P18.layerTape κ ++ rep steps.length (P18.layerTape κ) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layer6 L κ s cl hpt) fun c hc ↦ fq_layers6 κ steps c hc

/-- The items of `kHead6` (zero-midstate `16:1` RMFE `D = 24, S = 1`: `G(3) D(4)` + 24 layers). -/
def headCoreItems (κ : ℕ) : List Item :=
  [.G 3, .D 4] ++ rep 24 (P18.layerTape κ)

/-- **Rows 6–8** follow their items (`inst` of `κ` coordinates). -/
theorem fq_kHead6 (κ : ℕ) (inst output : List E2) (hi : inst.length = κ) :
    FollowsQ (fun hd : TreeHeadOut ↦ hd.claim.point.length = κ - 4) (kHead6 κ inst output)
      (opsOf L (headCoreItems κ)) := by
  unfold kHead6 headCoreItems
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_gPoint L _ 3 4) fun lanes _ ↦ ?_
  have hpt : (firstClaimT inst lanes output).point.length = κ - 4 := by simp [firstClaimT, hi]
  exact ((fq_layers6 L κ (List.range 24) _ hpt).congr (by rw [List.length_range])).bind_ret fun _ hc ↦ hc

/-- **The tree's input end** follows `treeEndItems` (zero-midstate `16:1` RMFE: 8 rounds). -/
theorem fq_treeEnd6 (κ : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (treeEnd6 κ claim) (opsOf L (rep 8 (rnd 2 2)) ++ opsOf L [.E 64]) := by
  unfold treeEnd6
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

theorem ops_K (n : ℕ) : opsOf L [.K n] = List.replicate n .rd := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_rd]
  simp [Lvm6.PO]

theorem fq_kRead : FollowsQ (fun _ ↦ True) kRead [.rd] := by
  unfold kRead
  exact fq_readScalar.bind_ret fun _ _ ↦ trivial

theorem fq_kReads : ∀ n, FollowsQ (fun l : List K ↦ l.length = n) (kReads n) (opsOf L [.K n])
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [ops_K, List.replicate_succ]
    exact FollowsQ.bind (o₁ := [.rd]) fq_kRead fun _ _ ↦
      ((fq_kReads n).congr (ops_K L n)).bind_ret fun _ h ↦ by simp [h]

theorem treeItems_eq (κ : ℕ) : treeItems κ = [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++
    ([.E 21] ++ (headCoreItems κ ++ (rep 8 (rnd 2 2) ++ [.E 64])))))) := by
  simp only [treeItems, Shape.treePart, ↓reduceIte, Shape.keccakCoreTape, headCoreItems,
    List.append_assoc, List.cons_append, List.nil_append, show κ - 1 - 1 = κ - 2 by omega]
  rfl

theorem linkItems_eq (hk : ℕ) : linkItems hk = rep (hk + 5) [.G 1] ++ (rep hk (rnd 2 2) ++ [.E 4]) := by
  simp only [linkItems, List.append_assoc]

/-- **The tree batch follows `treeItems κ`** (FORMAT6 §6.2, zero-midstate `D = 24, S = 1`). -/
theorem treeProg_follows (κ : ℕ) (hκ : 4 ≤ κ) : Follows (treeProg κ) (opsOf L (treeItems κ)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [treeItems_eq]
  simp only [opsOf_append]
  unfold treeProg
  refine FollowsQ.bind (fq_kReads L 4) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 5 (κ - 2)) fun ρ hρ ↦
    FollowsQ.bind (fq_e2Reads L 8) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 1) fun u _ ↦
    FollowsQ.bind (fq_e2Reads L 21) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_kHead6 L κ (u :: ρ) _ (by simp only [List.length_cons, hρ]; omega))
    fun _ _ ↦ (fq_treeEnd6 L _ _).bind_ret fun _ _ ↦ trivial

/-- **The sponge link follows `linkItems hk`** (FORMAT6 §T). -/
theorem ksLink_follows (hk xl : ℕ) (rows : List ℕ) :
    Follows (ksLinkProgE2 hk xl rows) (opsOf L (linkItems hk)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [linkItems_eq, opsOf_append, opsOf_append]
  unfold ksLinkProgE2
  exact FollowsQ.bind (fq_e2Samples L _ 1 _) fun _ _ ↦ FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) hk _)
    fun _ _ ↦ (fq_e2Reads L 4).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-! ## No commitment -/

open VerifierProgram in
theorem nc_of_follows {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (hc : ∀ ht w, Op.cap ht w ∉ os) : Stmt.noCommit p := fun _ _ hr ↦ NoCommit.reach_commits (h.noCommit hc) hr

/-- The items whose ops are reads and draws only. -/
def simpleB : Item → Bool
  | .E _ => true
  | .K _ => true
  | .G _ => true
  | .D _ => true
  | _ => false

/-- All items simple. -/
def AllS (its : List Item) : Prop := ∀ it ∈ its, simpleB it = true

theorem ops_nocap : ∀ its : List Item, AllS its → ∀ ht w, Op.cap ht w ∉ opsOf L its
  | [], _, _, _ => by simp [opsOf, V.Prims.walk, Lvm6.PO]
  | it :: its, hs, ht, w => by
    rw [show it :: its = [it] ++ its from rfl, opsOf_append, List.mem_append, not_or]
    refine ⟨?_, ops_nocap its (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)) ht w⟩
    have h0 := hs it List.mem_cons_self
    cases it with
    | E n => rw [ops_E]; simp [List.mem_replicate]
    | K n => rw [ops_K]; simp [List.mem_replicate]
    | G g => rw [ops_G]; simp
    | D n => rw [ops_D]; simp [List.mem_replicate]
    | _ => simp [simpleB] at h0

theorem allS_append {a b : List Item} (ha : AllS a) (hb : AllS b) : AllS (a ++ b) := by
  intro it hit
  rcases List.mem_append.mp hit with h | h
  exacts [ha it h, hb it h]

theorem allS_rep {x : List Item} (hx : AllS x) (m : ℕ) : AllS (rep m x) := by
  intro it hit
  simp only [rep, List.mem_flatten, List.mem_replicate] at hit
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hit
  exact hx it hl

theorem allS_rnd (n g : ℕ) : AllS (rnd n g) := by simp [AllS, rnd, simpleB]

theorem allS_layer (κ : ℕ) : AllS (P18.layerTape κ) := by
  rw [layer_items]
  exact allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (allS_rep (allS_rnd 2 2) _)
      (allS_append (allS_rep (allS_rnd 3 2) _)
        (allS_append (by simp [AllS, simpleB]) (by simp [AllS, simpleB])))))

theorem allS_head (κ : ℕ) : AllS (headCoreItems κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_rep (allS_layer κ) _)

/-- **The tree batch commits nothing.** -/
theorem treeProg_noCommit (κ : ℕ) (hκ : 4 ≤ κ) : Stmt.noCommit (treeProg κ) := by
  refine nc_of_follows (treeProg_follows [] κ hκ) (ops_nocap [] _ ?_)
  rw [treeItems_eq]
  exact allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB]) (allS_append (allS_head κ)
      (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))))))

/-- **The sponge link commits nothing.** -/
theorem ksLink_noCommit (hk xl : ℕ) (rows : List ℕ) : Stmt.noCommit (ksLinkProgE2 hk xl rows) := by
  refine nc_of_follows (ksLink_follows [] hk xl rows) (ops_nocap [] _ ?_)
  rw [linkItems_eq]
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _) (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB]))

end Lvm6.QK

end ScopeLvm6QKFollow

section ScopeLvm6NodeFinMA
-- New for lvm6 (WP NODE5a). The batch's `MA` hypothesis of CC's final level (`ClaimsOk`'s last field) from
-- weights that are multiaffine at every length: any coordinate, any rotation, the batch, the ring claims.



/-!
# Multiaffine at every length (WP NODE5a)

`ccG_tail` asks `Whir.MA 24 (fun y ↦ (batch λ cs).1 (y.drop 6 ++ y.take 6))`: affine in each of the first 24
coordinates of a point of **any** length. This follows when each weight is `IsMA ν` for every `ν`:
* **`IsMA.coord`**: `IsMA μ f` is affine in the coordinate after any prefix (points of length `μ`).
* **`MA_of_coord`**: `MA n g` from affinity after every prefix shorter than `n`.
* **`MA_rot`**: `∀ ν, IsMA ν f` gives `MA n` of `f` at the rotated point `y.drop k ++ y.take k` (any `n`, `k`).
* **`isMA_batch`**: the batch of claims multiaffine at every length is so.
* **`isMA_ringOf`**: a ring claim (`ringOf`) is multiaffine at every length (`ringWeight_eq`: the weight's folds as
  `idxSum` of zipped products; the same statement as `Lvm6RingMap`'s private `ringWeight_fold`, re-proved here).
-/

set_option autoImplicit false

namespace Lvm6.Node.Fin

open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.Ring

/-- **Affine in any coordinate**: on points of length `μ`, an `IsMA μ` function is affine in the coordinate after
any prefix `P`. -/
theorem IsMA.coord : ∀ (P : List E2) {μ : ℕ} {f : List E2 → E2}, IsMA μ f → ∀ (S : List E2) (X : E2),
    P.length + 1 + S.length = μ → f (P ++ X :: S) = (1 + X) * f (P ++ 0 :: S) + X * f (P ++ 1 :: S)
  | [], μ, f, h, S, X, hl => by
    obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by simp only [List.length_nil] at hl; omega⟩
    exact h.1 X S (by simp only [List.length_nil] at hl; omega)
  | p :: P, μ, f, h, S, X, hl => by
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
    obtain ⟨haff, h0, h1⟩ := h
    have hY : ∀ Y : E2, (P ++ Y :: S).length = m := fun Y ↦ by simp only [List.length_append, List.length_cons]; omega
    have e0 := IsMA.coord P h0 S X (by omega)
    have e1 := IsMA.coord P h1 S X (by omega)
    beta_reduce at e0 e1
    simp only [List.cons_append]
    rw [haff p _ (hY X), haff p _ (hY 0), haff p _ (hY 1), e0, e1]
    ring

/-- **`MA n` coordinate by coordinate**: affine after every prefix shorter than `n`. -/
theorem MA_of_coord : ∀ (n : ℕ) (g : List E2 → E2),
    (∀ (P : List E2) (X : E2) (x : List E2), P.length < n →
      g (P ++ X :: x) = (1 - X) * g (P ++ 0 :: x) + X * g (P ++ 1 :: x)) → Whir.MA n g
  | 0, _, _ => trivial
  | n + 1, g, h => ⟨fun X x ↦ h [] X x (Nat.succ_pos n), fun X ↦ MA_of_coord n (fun x ↦ g (X :: x))
      fun P Y x hP ↦ h (X :: P) Y x (by simp only [List.length_cons]; omega)⟩

/-- A rotation moves a coordinate to another place and keeps the rest. -/
theorem rot_split (k : ℕ) (P x : List E2) : ∃ A B : List E2, A.length + 1 + B.length = P.length + 1 + x.length ∧
    ∀ Y : E2, (P ++ Y :: x).drop k ++ (P ++ Y :: x).take k = A ++ Y :: B := by
  by_cases hk : k ≤ P.length
  · refine ⟨P.drop k, x ++ P.take k, by simp only [List.length_drop, List.length_append, List.length_take]; omega,
      fun Y ↦ ?_⟩
    rw [List.drop_append_of_le_length hk, List.take_append_of_le_length hk]
    simp only [List.append_assoc, List.cons_append]
  · obtain ⟨j, hj⟩ : ∃ j, k = P.length + 1 + j := ⟨k - P.length - 1, by omega⟩
    refine ⟨x.drop j ++ P, x.take j, by
      simp only [List.length_append, List.length_drop, List.length_take]; omega, fun Y ↦ ?_⟩
    rw [List.drop_append, List.take_append, hj,
      List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
      show P.length + 1 + j - P.length = j + 1 by omega]
    simp only [List.nil_append, List.drop_succ_cons, List.take_succ_cons, List.append_assoc]

/-- **`MA` at a rotated point** from multiaffinity at every length. -/
theorem MA_rot {f : List E2 → E2} (hf : ∀ ν, IsMA ν f) (n k : ℕ) :
    Whir.MA n (fun y ↦ f (y.drop k ++ y.take k)) := by
  refine MA_of_coord n _ fun P X x _ ↦ ?_
  obtain ⟨A, B, -, hAB⟩ := rot_split k P x
  simp only [hAB]
  rw [IsMA.coord A (hf (A.length + 1 + B.length)) B X rfl, CharTwo.sub_eq_add]

/-! ## The batch and the ring claims -/

theorem isMA_polyEval (lam : E2) {ν : ℕ} : ∀ (cs : List Claim), (∀ c ∈ cs, IsMA ν c.1) →
    IsMA ν (fun x ↦ polyEvalF (cs.map fun c ↦ c.1 x) lam)
  | [], _ => (isMA_const 0 ν).congr fun p _ ↦ by simp [polyEvalF]
  | c :: cs, h => by
    have ih := isMA_polyEval lam cs fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    refine ((ih.smul lam).add (h c List.mem_cons_self)).congr fun p _ ↦ ?_
    simp only [List.map_cons, polyEvalF, List.foldr_cons]
    ring

/-- **The batch of claims multiaffine at every length is so.** -/
theorem isMA_batch (lam : E2) (cs : List Claim) (h : ∀ c ∈ cs, ∀ ν, IsMA ν c.1) :
    ∀ ν, IsMA ν (batch lam cs).1 := fun ν ↦
  (isMA_polyEval lam cs fun c hc ↦ h c hc ν).congr fun p _ ↦ (batch_fst lam cs p).symm

/-- The weight's inner fold (as `Lvm6RingMap`'s private `foldl_zip_prod`). -/
theorem foldl_zip_prod' (c : E2) : ∀ (r y : List E2),
    (List.zip r y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) c =
      c * (List.zipWith (fun x z ↦ 1 + x + z) r y).prod
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: r, b :: y => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_prod' _ r y, List.zipWith_cons_cons, List.prod_cons]
    ring

/-- **The ring weight's folds** (as `Lvm6RingMap`'s private `ringWeight_fold`), at a point of any length. -/
theorem ringWeight_eq (y : List E2) : ∀ (cs : List E2) (a : E2) (r : List E2),
    (cs.foldl (fun (acc : E2 × List E2) c ↦
      ((acc.1 + (List.zip acc.2 y).foldl (fun product (p : E2 × E2) ↦
        product * (1 + p.1 + p.2)) c), acc.2.map fun value ↦ value * value)) (a, r)).1 =
      a + idxSum cs fun k ↦ (List.zipWith (fun x z ↦ 1 + x + z) (r.map (· ^ 2 ^ k)) y).prod
  | [], a, r => by simp [idxSum]
  | c :: cs, a, r => by
    rw [List.foldl_cons]
    dsimp only
    rw [ringWeight_eq y cs, foldl_zip_prod', idxSum]
    have e : ((fun x : E2 ↦ x ^ 2 ^ 0) = id) := by funext x; simp
    have e' : ∀ k : ℕ, ((fun x : E2 ↦ x ^ 2 ^ k) ∘ fun value ↦ value * value) =
        fun x ↦ x ^ 2 ^ (k + 1) := fun k ↦ by
      funext x
      simp only [Function.comp]
      rw [← sq, ← pow_mul, pow_succ 2 k, mul_comm]
    simp only [List.map_map, e, List.map_id, e']
    ring

theorem isMA_idxSum {ν : ℕ} : ∀ (cs : List E2) (G : ℕ → List E2 → E2), (∀ k, IsMA ν (G k)) →
    IsMA ν (fun x ↦ idxSum cs fun k ↦ G k x)
  | [], _, _ => (isMA_const 0 ν).congr fun p _ ↦ by simp [idxSum]
  | c :: cs, G, h => ((h 0).smul c |>.add (isMA_idxSum cs (fun k ↦ G (k + 1)) fun k ↦ h (k + 1))).congr
      fun p _ ↦ by simp only [idxSum]

/-- **A ring claim is multiaffine at every length.** -/
theorem isMA_ringOf (c : SliceClaim) (f g : List E2) : ∀ ν, IsMA ν (ringOf c f g).1 := by
  intro ν
  have hz : ∀ k ν, IsMA ν (fun y ↦ (List.zipWith (fun x z ↦ 1 + x + z) (c.pt.map (· ^ 2 ^ k)) y).prod) :=
    fun k ν ↦ isMA_zipProd _ (fun r t ↦ by linear_combination (-(t * (r + 1))) * two_eq_zero_E2) ν _
  have hW : ∀ ν, IsMA ν (fun y ↦ 0 + idxSum (ringCoefficients f g) fun k ↦
      (List.zipWith (fun x z ↦ 1 + x + z) (c.pt.map (· ^ 2 ^ k)) y).prod) := fun ν ↦
    (isMA_idxSum _ _ fun k ↦ hz k ν).congr fun p _ ↦ by rw [zero_add]
  refine (isMA_take hW c.pt.length ν).congr fun p _ ↦ ?_
  simp only [ringOf, ringClaim, Lvm6.Ring.ringWeight, ← ringWeight_eq]
  simp [eqEvalF]

end Lvm6.Node.Fin

end ScopeLvm6NodeFinMA

section ScopeLvm6NodeLanes
-- New for lvm6 (WP NODE, coordinator's request). The circuit's lane geometry (`QK.layItems`/`layEnd`) against
-- the stream geometry of the plan of `sched6 P17` (PORT17: the node's shape) (CA's `planOf`, FORMAT6 v2.5.3 §3–§5), item by item, by the kernel.





/-!
# The circuit's lanes are the schedule's (`laneChk_P17`)

**Decision (layout disagreement).** FORMAT6 v2.5.3 and V1's walk (`Lvm6VSched`: `queriesI (.pos i _) = draws`,
`fsLensAux (.pos i _) = (32 + b + 8) :: replicate (draws − 1) 32`, one nonce) read `pos i g` as the ground group
`G g` followed by `D(draws − 1)`; CA2's `itOfs` maps it to `[G g, D (d − 1)]`. So CB's form (two slots, the
nonce and the first draw, then the next buffer) and CD's (no slot) both miscount when `draws > 1`. `QK.layItems`
now lays `pos i g` as `G g, D (posD i)` (`posD i = draws − 1` of level `i` of `P17`), and a cap `cap i` as its
`4·2^lv` lanes (its bytes are buffered into the next query, `fsLensAux`), with no event.

**The check.** `laneWalk` walks `sched6 P17` and, in step, the plan's entries from entry 2 (after `q₀` and the
seed): `off` is the stream byte offset of the current chain entry (`40 + len` bytes each: length word, query,
answer; `bOff6`), `pend` the lanes buffered since the last draw. At every item it asks that the circuit's lane
(`layEnd` of the items before it, from the first buffer) is the stream's: `off / 8 + 5 + pend`. A draw (`G`, `D`,
`B`, `pos`) consumes `queriesI` entries; `E k`, `K k`, `cap i` add `2k`, `k`, `capL i` pending lanes; an opening
consumes its `t·(1 + path)` entries and the walk resynchronises after it; there it also asks (LAY2, CC8's
request) that the lane after the openings is CC's `a + t·openStride` (`openStrideV`: the leaf entry's `lb/8 + 5`
lanes and `path` node entries of 13), from the opening's lane `a`, and at the final level that `a` is CC-8's
cursor `finOpenAt = aL + 27ℓ + 2nf + 10 + 9kq` (`finOff17`: `ℓ = 4`, `nf = P17.finalLen = 8`, `kq = 2`, i.e.
`aL + 152`) from
the level's first lane `aL` (the lane after level 3's openings). So `layFin`'s tail rounds `R(2, gT)` start at
the lane the stream puts them (they are then checked item by item as before).
**`laneChk_P17`**: the walk accepts the whole schedule of `P17` (`decide +kernel`).
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm6.Q (planOf eLane6 bOff6 lens6 PE6)
open Lvm.QLink (slenS)
open Lvm6.QK (layEnd capL)

/-- **CC's `openStride`** on V's level (CC §2): the leaf entry (`lb/8 + 5` lanes) and `path` node entries of
13 lanes each. -/
def openStrideV (l : V.Lev) : ℕ := l.lb / 8 + 5 + 13 * l.path

/-- **CC-8's cursor offset** at the final level (`finOpenAt nf kq ℓ a = a + 27ℓ + 2nf + 9 + 10 + 9kq`; `ℓ = 5`,
`nf = P17.finalLen = 517`, `kq = 3`). -/
def finOff17 : ℕ := 27 * 5 + 2 * P17.finalLen + 9 + 10 + 9 * 3

/-- **The lane walk** (see the module doc); `aL` is the lane after the last opening (the current level's first). -/
def laneWalk (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _ => true
  | it :: its, lens, a, off, pend, aL =>
    (a == off / 8 + 5 + pend) &&
      match it with
      | .E k => laneWalk L its lens (layEnd [it] a) off (pend + 2 * k) aL
      | .K k => laneWalk L its lens (layEnd [it] a) off (pend + k) aL
      | .cap i => laneWalk L its lens (layEnd [it] a) off (pend + capL i) aL
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + slenS (lens.take n)
        let lv := L.getD i default
        (off' / 8 + 5 == a + lv.t * openStrideV lv) && (i + 1 != L.length || a == aL + finOff17) &&
          laneWalk L its (lens.drop n) (off' / 8 + 5) off' 0 (off' / 8 + 5)
      | _ =>
        let n := V.queriesI L it
        laneWalk L its (lens.drop n) (layEnd [it] a) (off + slenS (lens.take n)) 0 aL

/-- The plan's lengths from entry 2, and entry 2's stream offset. -/
def lens2 : List ℕ := (lens6 (planOf P17)).drop 2

def off2 : ℕ := bOff6 (planOf P17) 2

/-- **The check**: the walk accepts `sched6 P17` from entry 2's buffer, and every entry of the plan is used. -/
def laneChk : Bool :=
  laneWalk P17.levs (sched6 P17) lens2 (off2 / 8 + 5) off2 0 (off2 / 8 + 5) &&
    (V.queriesOf P17.levs (sched6 P17) == lens2.length)

/-- **The circuit's lanes are the schedule's** at `P17` (kernel). -/
theorem laneChk_P17 : laneChk = true := by
  unfold laneChk lens2 off2
  rw [Lvm6.planOf_P17_eq, Lvm6.sched6_P17_eq]
  decide +kernel

end Lvm6.Node

end ScopeLvm6NodeLanes

section ScopeLvm6QLinkP17
-- New for lvm6 (PORT17 L1): `Q_link`'s static checks at `P17` (`Lvm6QLinkP18`'s form, KDQ's memo pattern), the
-- openings' literal (`Lvm6QFast.opensTabP18`'s form) and the simulation's static facts (`Lvm6QDriveV.simOK_P18`'s).





/-!
# `Q_link`'s static checks at `P17` (Strike 2B, `M = 22`)

The plan of `P17`'s schedule (`planOf`, `phiVars = 43`, `|HDR| = 824`, the seed `a₀ ‖ HDR` of 856 bytes, 3263
entries) passes the bridge's stream facts (`streamOkL6`), its openings `opens6` match it (`opensOK`), and `qOk6`
holds at **every** layout with `m ≥ 16`, `K ≥ 6`, `aQ ≥ 11` (CD's `STREAM` at `P17` is `2^16` words, `m = 16`).
Each check rewrites `planOf P17` and `opensP17` to their literals (`planP17`, `opensTabP17`) and decides
the kernel-friendly copy of the check (`Lvm6QFast`), so no check rebuilds the plan.

**`cdConsts_P17`**: CD's constants at `P17` (`sB = 31 * 2^11`, `STREAM = 2^16` words) against the plan.

**`simOK_P17`**: the static facts of `V_S`'s simulation (`Lvm6QDriveV.simOK`) hold at `P17`.
-/

set_option autoImplicit false

namespace Lvm6

open Q

/-- **The openings of `P17`'s plan**, written out. -/
noncomputable def opensTabP17 : List Open6Q :=
  ([
    ⟨989, 56, 256, 19, 21, 978, 6, 2, 32⟩,
    ⟨2140, 38, 256, 17, 19, 2132, 6, 960, 32⟩,
    ⟨2839, 26, 512, 15, 17, 2835, 7, 2118, 32⟩] : List Open6Q)

/-- **The openings of `P17`'s plan are `opensTabP17`.** -/
theorem opens6_P17 : opens6 (lvOf P17) (itsOf P17) = opensTabP17 := by
  unfold itsOf
  rw [sched6_P17_eq]
  decide +kernel

end Lvm6

namespace Lvm6.Q

open Lvm.QLink

/-- The openings of `P17`'s plan. -/
def opensP17 : List Open6Q := opens6 (lvOf Lvm6.P17) (itsOf Lvm6.P17)

/-- **`opensP17` is the literal `opensTabP17`.** -/
theorem opensP17_eq : opensP17 = Lvm6.opensTabP17 := Lvm6.opens6_P17

theorem streamOkP17 : streamOkL6 (planOf Lvm6.P17) = true := by
  rw [Lvm6.planOf_P17_eq, streamOkL6_eq_F]
  decide +kernel

theorem opensOKP17 : opensOK (planOf Lvm6.P17) opensP17 = true := by
  rw [Lvm6.planOf_P17_eq, opensP17_eq, opensOK_eq_F]
  decide +kernel

theorem qOkSP17 : qOkS6 (planOf Lvm6.P17) opensP17 16 6 11 = true := by
  rw [Lvm6.planOf_P17_eq, opensP17_eq, qOkS6_eq_F]
  decide +kernel

/-- **`qOk6` at `P17`**, for every layout with `m ≥ 16`, `K ≥ 6`, `aQ ≥ 11` (CD at `P17`: `m = 16`). -/
theorem qOkP17 (lay : Layout6) (hm : 16 ≤ lay.m) (hK : 6 ≤ lay.K) (haQ : 11 ≤ lay.aQ) :
    qOk6 (planOf Lvm6.P17) opensP17 lay = true :=
  qOk6_of_S streamOkP17 (qOkS6_mono qOkSP17 hm hK haQ)

/-- **CD's constants against the plan at `P17`** (`sB = 31 * 2^11`, `STREAM = 2^16`). -/
theorem cdConsts_P17 :
    Lvm6.P17.phiVars = 43 ∧ Lvm6.hdrLen Lvm6.P17 = 824 ∧ ((planOf Lvm6.P17).getD 0 default).len = 7 ∧
      ((planOf Lvm6.P17).getD 1 default).len = 856 ∧ 2 ≤ (planOf Lvm6.P17).length ∧
      17 * nBlk (hashedLen6 (planOf Lvm6.P17)) ≤ 31 * 2 ^ 11 ∧ 31 * 2 ^ 11 + 2 * 597 ≤ 2 ^ 16 := by
  rw [Lvm6.planOf_P17_eq]
  decide +kernel

/-- **The static facts hold at `P17`.** -/
theorem simOK_P17 : simOK Lvm6.P17 = true := by
  unfold simOK
  rw [planOf_P17.1, Lvm6.planOf_P17_eq, Lvm6.sched6_P17_eq]
  decide +kernel

end Lvm6.Q

end ScopeLvm6QLinkP17

section ScopeLvm6XP18
-- lvm6 X5 (at `P17` since PORT17 X1): the trace-entry lengths from CD's plan and their kernel-checked facts (one evaluation), for `nodeOutIR`;
-- X6a (F-X5): the lengths as 15 blocks of runs (`blocksD`) and the compressed left segment `leftSegD`.




/-!
# `lensD`, `leafLsD` and the facts, at `P17` (Strike 2B, `M = 22`)

`lensD = ((planOf P17).drop 1).map len` (3262 entries), `leafLsD = [256, 512]`; `factsD` (four `decide +kernel`s
over L1's plan memo `planP17`): the classifier is the plan's, every length is `≡ 0 mod 8` and `< 2^32`,
`6 + lanesOf lensD = 50211`, and `lensD = 856 :: blkLens blocksD`. **`leftSegD = leftSegB leafLsD 856 blocksD`**:
`segOut_leftSegD` (it denotes `leftSeg leafLsD lensD`), and by a kernel evaluation of the 15 blocks only
(`factsB`): `okX`, depth 2, cost 3253926, outputs 71540, size 9739, the proof's 21327 words.
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## The lengths (`P17`) -/

/-- **The query lengths of trace entries `1 … qS − 1` at `P17`** (CD's plan; entry 0 is `q₀`). -/
@[irreducible] def lensD : List ℕ := ((Lvm6.Q.planOf Lvm6.P17).drop 1).map Lvm6.Q.PE6.len

/-- **The leaf lengths** (`P17` Strike 2B): level 0 and level 1 32-word rows (256 B), level 2 64-word rows (512 B). -/
def leafLsD : List ℕ := [256, 512]

/-- **`P17`'s lengths as blocks**: `(t, rs)` is `t` repetitions of the runs `rs`, a run `(c, len)` is `c` entries of
length `len`. -/
def blocksD : List (ℕ × List (ℕ × ℕ)) :=
  [(1, [(1, 160), (1, 40), (21, 32), (1, 88), (16, 32), (1, 168), (1, 376), (4, 32)]),
    (24, [(1, 792), (14, 72), (12, 88)]),
    (1, [(8, 72), (1, 1064), (11, 40), (1, 440), (7, 32), (1, 88), (14, 72)]),
    (2, [(12, 88), (15, 72)]),
    (1, [(12, 88), (8, 72), (1, 88), (7, 72), (1, 1064), (16, 40), (12, 72), (1, 104), (19, 40), (20, 72), (1, 88), (21, 72), (1, 168), (1, 40), (1, 744), (1, 32), (1, 40), (32, 32)]),
    (5, [(1, 104), (1, 32)]),
    (1, [(1, 112), (1, 160), (1, 40), (16, 32), (1, 56), (10, 32)]),
    (56, [(1, 256), (19, 64)]),
    (4, [(1, 104), (1, 32)]),
    (1, [(1, 96), (1, 160), (1, 40), (12, 32), (1, 56), (7, 32)]),
    (38, [(1, 256), (17, 64)]),
    (5, [(1, 104), (1, 32)]),
    (1, [(1, 4208), (1, 40), (3, 32)]),
    (26, [(1, 512), (15, 64)]),
    (1, [(8, 72)])]

/-- `EK6.leaf` as a `Bool` match (the kernel evaluates it faster than the derived `DecidableEq`). -/
def isLeafB : Lvm6.Q.EK6 → Bool
  | .leaf => true
  | _ => false

theorem decide_eq_leaf (k : Lvm6.Q.EK6) : decide (k = .leaf) = isLeafB k := by cases k <;> rfl

theorem decide_mem_leafLsD (n : ℕ) : decide (n ∈ leafLsD) = (n == 256 || n == 512) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, leafLsD, List.mem_cons, List.not_mem_nil, or_false]

/-- The `P17` facts, one kernel evaluation over `planP17`: the classifier is the plan's (an entry has a leaf length iff it is a
leaf), every length is a multiple of 8 below `2^32`, the stream's lanes, the blocks. -/
theorem factsD :
    ((Lvm6.Q.planOf Lvm6.P17).all (fun e => decide (e.len ∈ leafLsD) == decide (e.k = .leaf)) &&
      lensD.all (fun len => len % 8 == 0 && decide (len < 2 ^ 32)) &&
      lanesOf lensD == 50205 && lensD == 856 :: blkLens blocksD) = true := by
  -- the classifier as `Bool` matches: about half the kernel time of the `decide`s' instances
  have hA : (fun e : Lvm6.Q.PE6 => decide (e.len ∈ leafLsD) == decide (e.k = .leaf)) =
      fun e => (e.len == 256 || e.len == 512) == isLeafB e.k := by
    funext e; rw [decide_eq_leaf, decide_mem_leafLsD]
  rw [hA]; unfold lensD; rw [Lvm6.planOf_P17_eq]
  -- four kernel evaluations (each under the per-unit budget) instead of one
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel

theorem leafLsD_spec : ∀ e ∈ Lvm6.Q.planOf Lvm6.P17, (e.len ∈ leafLsD ↔ e.k = .leaf) := by
  have h := factsD
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_decide] at h
  exact h.1.1.1

theorem lensOK : ∀ len ∈ lensD, len % 8 = 0 ∧ len < 2 ^ 32 := by
  have h := factsD
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.1.2

theorem lanesD : 6 + lanesOf lensD = 50211 := by
  have h := factsD
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]

theorem lensD_blocks : lensD = 856 :: blkLens blocksD := by
  have h := factsD
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-! ## The compressed left segment -/

/-- **The left child's segment at `P17`**, compressed. -/
def leftSegD : Seg := leftSegB leafLsD 856 blocksD

/-- **`leftSegD` denotes the unrolled `leftSeg`.** -/
theorem segOut_leftSegD (W : ℕ → Word) : segOut W false 0 leftSegD = segOut W false 0 (leftSeg leafLsD lensD) := by
  rw [leftSegD, segOut_leftSegB, ← lensD_blocks]

/-- The compressed segment's static facts, one kernel evaluation over the 15 blocks. -/
theorem factsB :
    (okX leftSegD && depthSeg leftSegD == 2 && segCost leftSegD == 3253926 && segOuts leftSegD == 71540 &&
      segSize leftSegD == 9739 && segLen false (pSegB leafLsD 856 blocksD) == 21327) = true := by
  decide +kernel

theorem okX_left : okX leftSegD = true := by
  have h := factsB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem depth_left : depthSeg leftSegD = 2 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

theorem segCost_left : segCost leftSegD = 3253926 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

theorem segOuts_left : segOuts leftSegD = 71540 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

theorem segSize_left : segSize leftSegD = 9739 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

/-- The left child's proof at `P17` is 21327 words: `segLen` of the unrolled proof segment. -/
theorem pLen : segLen false (pSeg6 leafLsD lensD) = 21327 := by
  have h := factsB
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, ← segOut_length (fun _ => 0) false _ 0, ← segOut_length (fun _ => 0) false _ 0, lensD_blocks]
  rw [pSegB, pSeg6, segOut, segOut, segOut_blksF _ (shift_pieceSeg _ leafLsD), pSegs6_eq]

end Lvm6.X

end ScopeLvm6XP18

section ScopeLvm6QDTy
-- New for lvm6 (WP CD). The typed family's first gadgets with their HARs: the child's zerocheck
-- (`zero6`, CD-1) and A23 with the `accIn` tie (`qacc6`, CD-4), on CB's `Runs` calculus and round
-- gadgets (`Lvm6QKRun`, `Lvm6QKRound`) and season 1's `E2` kit (`LvmE2QWKit`).



/-!
# The zerocheck and A23 in the node circuit (generator and HAR)

Lanes from the lane `a` where the phase's items start (`layItems`, FORMAT6 §4):

* **`zero6 a gate`** (§6.4a rows 1–3): `τ_i` at the answer lanes `a + 1 + 10 i`; the 20
  equality-mode rounds from `a + 200` (`eqRounds6`, CB: `c₀ = claim + τ·(c₁ + c₂)`, from claim
  `0`); `A, B, C` at `a + 480`, `+ 2`, `+ 4`; the assertion `final = A·B + C`.
  **`zero6_har : ZeroHarStmt zero6`**.
* **`qacc6 … a gate`** (§6.4a rows 10–12): `κ` at `a + 1`, `a + 11`; `h` at `a + 20 + 2j`; `t` at
  `a + 109`. Assertions (gated): `h₀ = y_in`; `Σ h_j = Σ_o eq(κ, o)·v_o` (`h(0)`, `h(1)`); the
  child's `accOut` — the line from `accIn.pt` to `κ ‖ r_x ‖ r_y` at `t`, and `h(t)` (Horner) — equal
  to the node's own `accIn` cells (the tie). `Φ_Q` is not in the circuit: the program's third check
  is the promise. **`qacc6_har : AccHarStmt qacc6`**.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (zeroProgE accProgE lineE hEvalE yOwnE PhiQE phiVarsE selBitsE gTau gZero gKappa gT)
open Lvm6.KPack (packRoundsN sumcheckE2_eq_packRoundsN)

variable {c : Ctx} {M : Mem}

/-! ## Helpers -/

theorem fe2_eq_of_add {x y : FE2} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, fe2_add_self] using this

theorem ev2_eq_of_add {x y : C2} (h : x.val M + y.val M = 0) : ev2 M x = ev2 M y := by
  simp only [ev2, fe2_eq_of_add h]

theorem ev2_of_zero {z : C2} (h : z.val M = 0) : ev2 M z = 0 := by simp [ev2, h]

theorem map_ev2 (l : List C2) : l.map (ev2 M) = (l.map (C2.val M)).map FE2.toE2 := by
  rw [List.map_map]; rfl

theorem toE2_sum : ∀ l : List FE2, FE2.toE2 l.sum = (l.map FE2.toE2).sum
  | [] => by simp
  | x :: l => by simp [toE2_sum l]

/-- Gated equalities of two lists of `E2` values. -/
def assertEq2s (gate : Cell) : List C2 → List C2 → BM Unit
  | x :: xs, y :: ys => g2Add x y >>= fun d ↦ g2Assert d gate >>= fun _ ↦ assertEq2s gate xs ys
  | _, _ => pure ()

theorem hsA_assertEq2s {gate : Cell} (hg : gate.val M = 1) : ∀ (xs ys : List C2), xs.length = ys.length →
    HsA c M (assertEq2s gate xs ys) (fun _ ↦ xs.map (C2.val M) = ys.map (C2.val M))
  | [], [], _ => hsA_pure rfl
  | x :: xs, y :: ys, h => hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦
        hsA_mono (hsA_assertEq2s hg xs ys (by simpa using h)) fun _ hr ↦ by
          rw [List.map_cons, List.map_cons, hr, fe2_eq_of_add (hd.symm.trans h0)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Layouts -/

theorem layEnd_repG (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n [.G g]) a = a + 10 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repG g n]
    simp only [layEnd]; omega

theorem layEnd_repR2 (g : ℕ) : ∀ (n q : ℕ), layEnd (rep n (rnd 2 g)) q = q + 14 * n
  | 0, q => rfl
  | n + 1, q => by
    rw [rep_succ, layEnd_append, layEnd_repR2 g n]
    simp only [rnd, layEnd]; omega

/-! ## The zerocheck (CD-1) -/

/-- `τ`'s cells: the answers of the 20 ground draws. -/
def tauC (a : ℕ) : List C2 := (List.range xVars).map fun i ↦ ld2 (a + 1 + 10 * i)

/-- The lane of `A` (after `τ` and the rounds). -/
def zAbc (a : ℕ) : ℕ := a + 10 * xVars + 14 * xVars

/-- **The zerocheck gadget**: the rounds from claim `0`, then `final = A·B + C` (gated). -/
def zero6 (a : ℕ) (gate : Cell) : BM ZeroOutC :=
  g2Zero (ld2 a) >>= fun z ↦ eqRounds6 (a + 10 * xVars) z (tauC a) >>= fun rf ↦
    g2Mul (ld2 (zAbc a)) (ld2 (zAbc a + 2)) (ld2 (zAbc a + 4)) >>= fun ab ↦ g2Add rf.1 ab >>= fun d ↦
      g2Assert d gate >>= fun _ ↦ pure ⟨rf.2, [ld2 (zAbc a), ld2 (zAbc a + 2), ld2 (zAbc a + 4)]⟩

theorem gdraws_tauC (a : ℕ) : gdraws M a xVars = (tauC a).map (ev2 M) := by
  rw [tauC, List.map_map]; rfl

/-- **CD-1**: `zero6` re-executes the zerocheck. -/
theorem zero6_har : ZeroHarStmt zero6 := by
  intro a gate c M hg
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (eqRounds6_runs gZero (by norm_num) _ z (tauC a))) fun rf hrf ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun ab hab ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd ↦ ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦ hsA_pure ?_
  show Runs M (layItems zeroItems a) zeroProgE _
  have hlen : (tauC a).length = xVars := by simp [tauC]
  rw [ev2_of_zero hz, hlen] at hrf
  have hfin : ev2 M rf.1 = ev2 M (ld2 (zAbc a)) * ev2 M (ld2 (zAbc a + 2)) + ev2 M (ld2 (zAbc a + 4)) := by
    rw [ev2_eq_of_add (hd.symm.trans h0), ev2_mul hab]
  have hlay : layItems zeroItems a = layItems (rep xVars [.G gTau]) a ++
      (layItems (rep xVars (rnd 2 gZero)) (a + 10 * xVars) ++ layItems [.E 3] (zAbc a)) := by
    rw [zeroItems, layItems_append, layItems_append, layEnd_append, layEnd_repG, layEnd_repR2,
      List.append_assoc]; rfl
  unfold zeroProgE
  refine runs_bind' hlay (runs_e2Samples M (by norm_num) xVars a) fun τ hτ ↦ ?_
  subst hτ
  rw [sumcheckE2_eq_packRoundsN, bind_assoc, gdraws_tauC]
  refine runs_bind' rfl hrf fun res hres ↦ ?_
  simp only [pure_bind]
  refine runs_bind' (l₂ := []) rfl (runs_e2Reads M 3 (zAbc a)) fun v hv ↦ ?_
  subst hv
  refine runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ?_
  · show res.1 = _
    rw [hres.1, hfin]; rfl
  · refine ⟨hres.2, ?_⟩
    simp [scal, List.range_succ]

/-! ## A23 and the tie (CD-4) -/

/-- `κ`'s cells. -/
def kapC (a : ℕ) : List C2 := [ld2 (a + 1), ld2 (a + 11)]

/-- `h`'s cells (44 scalars). -/
def hC (a : ℕ) : List C2 := (List.range (phiVarsE + 1)).map fun j ↦ ld2 (a + 20 + 2 * j)

/-- `t`'s cell. -/
def tC (a : ℕ) : C2 := ld2 (a + 20 + 2 * (phiVarsE + 1) + 1)

/-- Horner from the last coefficient: `c₀ + t·(c₁ + t·(…))`. -/
def horner6 (z t : C2) : List C2 → BM C2
  | [] => pure z
  | x :: xs => horner6 z t xs >>= fun acc ↦ g2Mul t acc x

/-- `Σ_o eq(κ, o)·v_o` (the `eq` table from `[1]`). -/
def yOwn6 (z o : C2) (κ vs : List C2) : BM C2 := g2EqTab z [o] κ >>= fun tab ↦ g2Dot z (tab.zip vs)

/-- The line from `x` to `b` at `t`, coordinate by coordinate: `x_i + t·(x_i + b_i)`. -/
def line6 (z t : C2) (x b : List C2) : BM (List C2) :=
  mapB (fun i ↦ g2Add (x.getD i z) (b.getD i z) >>= fun d ↦ g2Mul t d (x.getD i z)) (List.range x.length)

/-- **A23 with the tie**: `h₀ = y_in`, `Σ h = y_own(κ)`, the child's `accOut` = the node's
`accIn` cells (`own`, `ownY`); all gated. -/
def qacc6 (_Q : Program) (_lay : Lay) (ain : List C2) (yIn : C2) (rxy vs own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM Unit :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
    assertEq2s gate [(hC a).getD 0 z] [yIn] >>= fun _ ↦
      g2Sum z (hC a) >>= fun s ↦ yOwn6 z o (kapC a) vs >>= fun y ↦ assertEq2s gate [s] [y] >>= fun _ ↦
        line6 z (tC a) ain (kapC a ++ rxy) >>= fun pts ↦ assertEq2s gate pts own >>= fun _ ↦
          horner6 z (tC a) (hC a) >>= fun hv ↦ assertEq2s gate [hv] [ownY]

theorem hs_horner6 {z t : C2} (hz : z.val M = 0) : ∀ xs : List C2,
    Hs c M (horner6 z t xs) (fun r ↦ ev2 M r = hEvalE (xs.map (ev2 M)) (ev2 M t))
  | [] => hs_pure (by simp [hEvalE, ev2_of_zero hz])
  | x :: xs => hs_bind (hs_horner6 hz xs) fun acc hacc ↦ hs_mono (hs_g2Mul t acc x) fun r hr ↦ by
      rw [ev2_mul hr, hacc, List.map_cons]
      simp only [hEvalE, List.foldr_cons]
      ring

theorem hEvalE_zero (x : E2) (xs : List E2) : hEvalE (x :: xs) 0 = x := by
  simp [hEvalE]

theorem hEvalE_one : ∀ xs : List E2, hEvalE xs 1 = xs.sum
  | [] => rfl
  | x :: xs => by
    have := hEvalE_one xs
    simp only [hEvalE, List.foldr_cons, one_mul, List.sum_cons] at this ⊢
    rw [this]

theorem hs_line6 {z t : C2} (x b : List C2) :
    Hs c M (line6 z t x b) (fun pts ↦ pts.map (C2.val M) = (List.range x.length).map fun i ↦
      t.val M * ((x.getD i z).val M + (b.getD i z).val M) + (x.getD i z).val M) :=
  hs_mapB _ _ (fun i ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
    rw [hr, hd]) _

theorem lineE_map (z t : C2) (x b : List C2) (hb : x.length = b.length) :
    lineE (x.map (ev2 M)) (b.map (ev2 M)) (ev2 M t) = (List.range x.length).map fun i ↦
      ev2 M (x.getD i z) + ev2 M t * (ev2 M (x.getD i z) + ev2 M (b.getD i z)) := by
  apply List.ext_getElem
  · simp [lineE, hb]
  · intro i h1 h2
    simp only [lineE, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getD_eq_getElem _ _ (by simp at h2; omega)]

theorem kapC_vals (a : ℕ) : gdraws M a 2 = (kapC a).map (ev2 M) := rfl

theorem hC_vals (a : ℕ) : scal M (a + 20) (phiVarsE + 1) = (hC a).map (ev2 M) := by
  rw [hC, List.map_map]; rfl

theorem yOwn_vals {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (κ0 κ1 v0 v1 v2 v3 : C2) :
    Hs c M (yOwn6 z o [κ0, κ1] [v0, v1, v2, v3]) (fun y ↦
      ev2 M y = yOwnE ([v0, v1, v2, v3].map (ev2 M)) ([κ0, κ1].map (ev2 M))) :=
  hs_bind (hs_g2EqTab hz [o] [κ0, κ1]) fun tab htab ↦ hs_mono (hs_g2Dot z _) fun y hy ↦ by
    obtain ⟨e0, e1, e2, e3, rfl⟩ : ∃ e0 e1 e2 e3, tab = [e0, e1, e2, e3] := by
      have hl := congrArg List.length htab
      simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.length_map, List.length_append,
        List.length_cons, List.length_nil] at hl
      match tab, hl with
      | [e0, e1, e2, e3], _ => exact ⟨e0, e1, e2, e3, rfl⟩
    simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.cons.injEq, and_true] at htab
    obtain ⟨h0, h1, h2, h3⟩ := htab
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hz, add_zero, zero_add] at hy
    simp only [yOwnE, dotF, eqKernelF, List.map_cons, List.map_nil, List.foldl, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right, ev2, hy, h0, h1, h2, h3, ho,
      FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    ring

/-- **CD-4**: `qacc6` re-executes A23 under the promise and ties the child's `accOut` to the
node's `accIn`. -/
theorem qacc6_har : AccHarStmt qacc6 := by
  intro Q lay ain yIn rxy vs own ownY hain hrxy hvs hown a gate c M hg
  obtain ⟨v0, v1, v2, v3, rfl⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
    match vs, hvs with
    | [v0, v1, v2, v3], _ => exact ⟨v0, v1, v2, v3, rfl⟩
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho ↦ ?_
  refine hsA_bind (hsA_assertEq2s hg _ _ rfl) fun _ hA1 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum _ _)) fun s hs ↦ ?_
  refine hsA_bind (hsA_of_hs (yOwn_vals hz ho _ _ v0 v1 v2 v3)) fun y hy ↦ ?_
  refine hsA_bind (hsA_assertEq2s hg _ _ rfl) fun _ hA2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_line6 (z := z) (t := tC a) ain (kapC a ++ rxy))) fun pts hpts ↦ ?_
  have hplen : pts.length = own.length := by
    have := congrArg List.length hpts
    simp only [List.length_map, List.length_range] at this
    rw [this, hain, hown]
  refine hsA_bind (hsA_assertEq2s hg _ _ hplen) fun _ hA3 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_horner6 hz (hC a))) fun hv hhv ↦ ?_
  refine hsA_mono (hsA_assertEq2s hg _ _ rfl) fun _ hA4 ↦ ?_
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA1 hA2 hA4
  -- the tie
  have hbl : ain.length = (kapC a ++ rxy).length := by
    simp [kapC, hain, hrxy, phiVarsE, selBitsE]; omega
  have hline : lineE (ain.map (ev2 M)) ((kapC a ++ rxy).map (ev2 M)) (ev2 M (tC a)) = own.map (ev2 M) := by
    rw [lineE_map z (tC a) ain _ hbl, map_ev2 own, ← hA3, hpts, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, ev2, FE2.toE2_add, FE2.fe2_mul_eq]
    ring
  have hhe : hEvalE ((hC a).map (ev2 M)) (ev2 M (tC a)) = ev2 M ownY := by
    rw [← hhv]; simp only [ev2, hA4]
  have htie : accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M a 2) (rxy.map (ev2 M))
      (scal M (a + 20) (phiVarsE + 1)) (ev2 M (ld2 (a + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) := by
    rw [accOut6, kapC_vals, hC_vals, ← List.map_append]
    exact Prod.ext hline hhe
  refine ⟨htie, fun hP hpw evs he ↦ ?_⟩
  -- the run
  have h0 : hEvalE ((hC a).map (ev2 M)) 0 = ev2 M yIn := by
    rw [show (hC a) = ld2 (a + 20 + 2 * 0) :: (List.range phiVarsE).map (fun j ↦ ld2 (a + 20 + 2 * (j + 1)))
      from by rw [hC, List.range_succ_eq_map]; simp [List.map_map, Function.comp_def]]
    rw [List.map_cons, hEvalE_zero]
    have : (hC a).getD 0 z = ld2 (a + 20 + 2 * 0) := by simp [hC]
    rw [← this]; simp only [ev2, hA1]
  have h1 : hEvalE ((hC a).map (ev2 M)) 1 = yOwnE ([v0, v1, v2, v3].map (ev2 M)) ((kapC a).map (ev2 M)) := by
    rw [hEvalE_one, show (kapC a).map (ev2 M) = [ld2 (a + 1), ld2 (a + 11)].map (ev2 M) from rfl, ← hy,
      map_ev2, ← toE2_sum]
    simp only [ev2, ← hA2, hs, hz, zero_add]
  have hl : layItems accItems a = layItems (rep 2 [.G gKappa]) a ++
      ((List.range (phiVarsE + 1)).map (fun i ↦ LEv.e (a + 20 + 2 * i)) ++
        layItems [.G gT] (a + 20 + 2 * (phiVarsE + 1))) := by
    rw [accItems, layItems_append, layEnd_repG]; rfl
  have hR : Runs M (layItems accItems a) (accProgE Q lay (ev2 M yIn) (ain.map (ev2 M)) (rxy.map (ev2 M))
      ([v0, v1, v2, v3].map (ev2 M))) (fun _ ↦ True) := by
    unfold accProgE
    refine runs_bind' hl (runs_e2Samples M (by norm_num) 2 a) fun κ hκ ↦ ?_
    refine runs_bind' rfl (runs_e2Reads M (phiVarsE + 1) (a + 20)) fun hs' hhs ↦ ?_
    refine runs_bind' (l₁ := [_, _]) (l₂ := []) rfl (runs_e2Sample M (by norm_num) _) fun t ht ↦ ?_
    subst hκ hhs ht
    refine runs_mono (runs_require ⟨?_, ?_, ?_⟩) fun _ _ ↦ trivial
    · rw [hC_vals]; exact h0
    · rw [hC_vals, kapC_vals]; exact h1
    · have e := congrArg Prod.fst htie
      have e2 := congrArg Prod.snd htie
      simp only [accOut6] at e e2
      rw [e, e2]; exact hP
  obtain ⟨out, h1', -⟩ := hR hpw evs he
  exact h1'

end Lvm6.QD

end ScopeLvm6QDTy

section ScopeLvm6NodeStmt
-- New for lvm6 (WP NODE). The node circuit's frozen statements: `node6` with the key pinned, what the
-- circuit establishes about the child, and the CA3 bridges (header check and magic of the reassembled proof).




/-!
# `node6`'s statements (WP NODE, frozen before any proof)

* **Finding (S), adopted by S (`lvm6/S` `5697db44`).** `Stmt.node6` quantified the verifying key `vk` of `Rel (accV VS vk)` with no tie to the
  header: `NodeSound6` has `HdrWF`, `stmtOk c x` and the good relation, none of which mentions `vk`. In node
  mode the relation asks `accV VS vk c' child`, whose signature check `SigOk vk …` depends on `vk`, while the
  circuit checks the child's signature against the header's key `x.vk` (`Q_sig`'s `vk` cells are `PUB` lanes).
  So `Stmt.node6` is unprovable in node mode for any satisfiable `rest`. The scheme's check `hdrOkWith … vk c`
  does compare the header's key with `vk` (byte 88), so the fix is one hypothesis: S's **`NodeSound6V`** adds
  `x.vk = vk`, and S's **`Stmt.hdrView_okV`** adds the conclusion `(hdrView P17 x).vk = vk` (`Lvm6Stmt`).
* **`ChildOk Φ vk c tr σ`**: what the node circuit establishes about the child's decoded trace `tr` and
  signature `σ`: the trace meets the plan for `c` (`LinkOk6`, CA-2), its header passes (`ChildHdr6`, CA-3), the
  grinds (`PowOK6`), V1's decision `F6 Φ` on `accOf` (the phase HARs), `σ` signs `traceDigest tr` under `vk`.
* **`Stmt.hdrOk_of_childHdr6`**, **`Stmt.isS_of_childHdr6`** (CA3's open items): on a linked trace of
  `planOf P17`, `ChildHdr6` gives `V_S`'s header check on the reassembled proof's `HDR`, and its first byte is
  `'S'`.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- The plan of the child proofs (`P17`, PORT17: the node's shape; `P18`'s plan is `planOf P18`). -/
abbrev P6 : List PE6 := planOf P17

/-- **What the node circuit establishes about the child** (decoded trace `tr`, signature `σ`, statement `c`,
key `vk`). -/
structure ChildOk (Φ : Phases) (vk c : Digest) (tr : Trace) (σ : Sig) : Prop where
  /-- The trace meets the plan for `c` (`Q_link`, CA-2). -/
  link : LinkOk6 P6 c tr
  /-- Its header passes `V_S`'s parse for `vk` and `c` (`Q_sig`'s header copy, CA-3). -/
  hdr : ChildHdr6 vk c tr
  /-- Every grind passes (the PoW range rows). -/
  pow : PowOK6 P6 tr
  /-- V1's decision on V1's transcript (the phase HARs along `prog6`). -/
  dec : F6 Φ P17 vk (reassemble6 P6 tr) (accOf P17 (reassemble6 P6 tr) tr) = true
  /-- `σ` signs the trace's digest (`Q_sig` and CB's trace digest). -/
  sig : SigOk vk (traceDigest tr) σ = true

/-- **CA3 open item 1**: on a linked trace, `ChildHdr6` is `V_S`'s header check on the reassembled `HDR`. -/
def Stmt.hdrOk_of_childHdr6 : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6 c tr → ChildHdr6 vk c tr →
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17.logN) vk c ((reassemble6 P6 tr).extract 0 (hdrLen P17)) = true

/-- **CA3 open item 2**: the reassembled proof of a linked trace whose header passes starts with `'S'`. -/
def Stmt.isS_of_childHdr6 : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6 c tr → ChildHdr6 vk c tr → isS (reassemble6 P6 tr) = true

end Lvm6.Node

end ScopeLvm6NodeStmt
