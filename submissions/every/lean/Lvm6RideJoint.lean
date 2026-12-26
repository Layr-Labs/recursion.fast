-- New for M-c3b (C7 stage 2, package 3, item E): the joint soundness statement of the stage-2 tree, sponge and typed
-- phases, its sequential special case, the composed specification re-closed on it, and the rider steps of the
-- program (`joins`, `ends`, the crossing at `closeR`) proved from package 2's lemmas.
import Lvm6RideDrv
import Lvm6AsmSpec

/-!
# The joint statement (E)

* **`Stmt.rideSpec mid SGood TGood`**: one `DoomSpec` of the program `mid sh x` (tree, sponge and typed phases in
  one program) from the good relation `GoodAll SGood TGood sh x` (`TreeOkAt ∧ SGood ∧ TGood`) to all of its
  claims. It replaces `Stmt.treeSpec`, `Stmt.spongeSpec6`, `Stmt.typedSpecE` in `PhaseSpecs`.
* **`rideSpec_seq`**: today's three statements give the joint one for their sequential composition `seqMid Φ`; so
  the joint statement is no stronger than what the top theorem uses today, only differently shaped.
* **`PhasesR`, `prog6R`, `PhaseSpecsR`, `spec6R`**: the composed program with one middle phase and its composed
  specification (`spec6`'s shape: from the empty history, acceptance only where a good candidate is pinned, every
  group within `εI`), proved from `PhaseSpecsR` exactly as `spec6` is from `PhaseSpecs`.
* **The rider steps of `treeProgR`** (package 2's lemmas on the program's own code):
  - `joinsSpec`: the joins before a host round, one `G 1` group per stretch (`joinSpec`, ledger `(1,1)`), from doom
    of "host claim and every joining rider's claim true" to doom of the combined claim;
  - `endsSpec`: the ends after a host round (`split_end`), given each driver end program's doom transfer
    (`EndOK`, the interface's end check);
  - `cross_bsum`: the crossing at `closeR` (`split_cross`, subtraction rule) in the program's `bsum`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open scoped ENNReal NNReal

/-! ## The statement -/

/-- **The joint doom transfer of the stage-2 middle phases**: from the good relation to the tree's, the sponge's
and the typed claims. -/
def Stmt.rideSpec (mid : Shape → Hdr → VerifierProgram (TreeOut × TreeOut × List StackClaim6))
    (SGood TGood : Hdr → Stack → Prop) : Prop :=
  ∀ sh x, DoomSpec (mid sh x) (GoodAll SGood TGood sh x)
    (fun o q ↦ o.1.Holds sh.M q ∧ o.2.1.Holds sh.M q ∧ ∀ c ∈ o.2.2, c.Holds sh.M q)

/-- Today's tree, sponge and typed phases in sequence, as one middle phase. -/
def seqMid (Φ : Phases) (sh : Shape) (x : Hdr) : VerifierProgram (TreeOut × TreeOut × List StackClaim6) :=
  Φ.tree sh x >>= fun t ↦ Φ.sponge sh x >>= fun s ↦ Φ.typed sh x >>= fun ty ↦ pure (t, s, ty)

/-- **The sequential special case**: today's three phase statements give the joint statement of their
composition. -/
theorem rideSpec_seq {Φ : Phases} {SGood TGood : Hdr → Stack → Prop} (ht : Stmt.treeSpec Φ.tree)
    (hs : Stmt.spongeSpec6 Φ.sponge SGood) (hty : Stmt.typedSpecE Φ.typed TGood) :
    Stmt.rideSpec (seqMid Φ) SGood TGood := by
  intro sh x C R G hC hS
  let G' : List Ev → Prop := fun h ↦ ∃ h₀ l, G h₀ ∧ h = h₀ ++ l
  have hC' : ∀ h₀ l, G' h₀ → C (h₀ ++ l) = C h₀ := by
    rintro _ l ⟨a, b, ha, rfl⟩
    rw [List.append_assoc, hC a (b ++ l) ha, hC a b ha]
  have hS' : ∀ h, G' h → (C h).Subsingleton := by
    rintro _ ⟨a, b, ha, rfl⟩
    rw [hC a b ha]; exact hS a ha
  have hJ : ∀ h₀ l, G' h₀ → G' (h₀ ++ l) := by
    rintro _ l ⟨a, b, ha, rfl⟩; exact ⟨a, b ++ l, ha, by rw [List.append_assoc]⟩
  have hG : ∀ h, G h → G' h := fun h hh ↦ ⟨h, [], hh, (List.append_nil h).symm⟩
  refine ⟨(((ht sh x C (fun q ↦ SGood x q ∧ TGood x q ∧ R q) G' hC' hS').some.frame G'
      (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun h hp ↦ ⟨⟨hG h hp.1, hp.2.mono fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩⟩, hG h hp.1⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_⟩
  refine (((hs sh x C (fun q ↦ t.Holds sh.M q ∧ TGood x q ∧ R q) G' hC' hS').some.frame G'
      (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hp ↦ ⟨⟨hp.2, hp.1.mono fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨h2, h1, h3, hR⟩⟩, hp.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦ ?_
  refine (((hty sh x C (fun q ↦ t.Holds sh.M q ∧ s.Holds sh.M q ∧ R q) G' hC' hS').some.frame G'
      (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hp ↦ ⟨⟨hp.2, hp.1.mono fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨h3, h2, h1, hR⟩⟩, hp.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦ ?_
  exact (Spec.ret (Post := fun (o : TreeOut × TreeOut × List StackClaim6) h ↦ Doomed C (fun q ↦
      (o.1.Holds sh.M q ∧ o.2.1.Holds sh.M q ∧ ∀ c ∈ o.2.2, c.Holds sh.M q) ∧ R q) h) (t, s, ty)).mono
    (fun _ hp ↦ hp.1.mono fun q ⟨⟨h1, h2, h3⟩, hR⟩ ↦ ⟨h3, h1, h2, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The composed program and its specification with one middle phase -/

/-- **The phase programs of stage 2**: the commitment, one middle phase (tree hosting riders, the sponge's and the
typed claims), ring switching and the batch, the opening. -/
structure PhasesR where
  commit : Shape → VerifierProgram StackClaim6
  ride : Shape → Hdr → VerifierProgram (TreeOut × TreeOut × List StackClaim6)
  ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6
  whir : Shape → StackClaim6 → VerifierProgram Bool

variable (Φ : PhasesR)

def batchJR (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (sl.length + st.length ≤ sh.J₀) >>= fun _ ↦ Φ.ring sh sl st

/-- §6.2–§6.6 with one middle phase. -/
def rest6R (sh : Shape) (x : Hdr) (c0 : StackClaim6) : VerifierProgram Bool :=
  Φ.ride sh x >>= fun o ↦
    batchJR Φ sh [o.1.slices, o.2.1.slices] (stackedOf c0 o.1 o.2.1 o.2.2) >>= fun cl ↦ Φ.whir sh cl

/-- **The composed stage-2 verifier program.** -/
def prog6R (sh : Shape) (_vk : Digest) (x : List UInt8) : VerifierProgram Bool :=
  Φ.commit sh >>= fun c0 ↦ rest6R Φ sh (hdrView sh x) c0

/-- Today's phases as stage-2 phases: the middle phase is the sequence (`seqMid`). -/
def Phases.toR (Φ : Phases) : PhasesR := ⟨Φ.commit, seqMid Φ, Φ.ring, Φ.whir⟩

/-- **Today's program is the special case**: `prog6 Φ = prog6R Φ.toR`. -/
theorem prog6_toR (Φ : Phases) : prog6 Φ = prog6R Φ.toR := by
  funext sh vk x
  simp only [prog6, prog6R, rest6, rest6R, Phases.toR, seqMid, batchJ, batchJR, bind_assoc, pure_bind]

/-- **The phase statements of stage 2**: `PhaseSpecs` with `rideSpec` in place of the tree, sponge and typed
statements. -/
structure PhaseSpecsR (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) : Prop where
  commit : Stmt.commitSpec6 I Φ.commit
  ride : Stmt.rideSpec Φ.ride SGood TGood
  ring : Stmt.ringSpec6 Φ.ring
  opening : Stmt.openSpec6 I Φ.whir
  listL : ∀ sh, (I sh).L₀ ≤ sh.L₀
  ncRide : ∀ sh x, Stmt.noCommit (Φ.ride sh x)
  ncRing : ∀ sh sl st, Stmt.noCommit (Φ.ring sh sl st)
  maCommit : Stmt.commitMA Φ.commit
  maRide : ∀ sh x, RetAll (fun o : TreeOut × TreeOut × List StackClaim6 ↦ (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧
    (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧ ∀ c ∈ o.2.2, c.Multiaffine sh.M) (Φ.ride sh x)

/-- **Today's phase statements give stage 2's** for `Φ.toR`. -/
theorem PhaseSpecs.toR {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (hncSeq : ∀ sh x, Stmt.noCommit (seqMid Φ sh x))
    (hmaSeq : ∀ sh x, RetAll (fun o : TreeOut × TreeOut × List StackClaim6 ↦
      (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧ (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧
        ∀ c ∈ o.2.2, c.Multiaffine sh.M) (seqMid Φ sh x)) :
    PhaseSpecsR Φ.toR I SGood TGood :=
  ⟨H.commit, rideSpec_seq H.tree H.sponge H.typed, H.ring, H.opening, H.listL, hncSeq, H.ncRing, H.maCommit,
    hmaSeq⟩

section ChainR

variable {Φ} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecsR Φ I SGood TGood) (sh : Shape)

noncomputable def batchSpecR (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) :
    Spec (batchJR Φ sh sl st)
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
/-- **No candidate good ⟹ rejection**, with one middle phase. -/
noncomputable def doomChainR (x : Hdr) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6R Φ sh x c0)
      (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh x q) h)
      (fun b _ ↦ b = false) εI 0 0 :=
  (((phaseSpec sh (H.ride sh x) (H.ncRide sh x) c0 (fun _ ↦ True)).retInv _ (H.maRide sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.mono fun q hq ↦ hq.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hma : (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧ (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧
      ∀ c ∈ o.2.2, c.Multiaffine sh.M then
  ((batchSpecR H sh [o.1.slices, o.2.1.slices] (stackedOf c0 o.1 o.2.1 o.2.2) (by simp)
      (stackedOf_ma h0 hma.1 hma.2.1 hma.2.2)).mono
    (fun _ hp ↦ ⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
      fun q hq ↦ by
      obtain ⟨hsl, hst⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsl
      simp only [stackedOf, List.mem_cons, List.mem_append, forall_eq_or_imp] at hst
      exact ⟨hst.1, ⟨⟨hsl.1, fun c hc ↦ hst.2 c (Or.inl hc)⟩, ⟨hsl.2, fun c hc ↦ hst.2 c (Or.inr (Or.inl hc))⟩,
        fun c hc ↦ hst.2 c (Or.inr (Or.inr hc))⟩, trivial⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  if hcl : cl.Multiaffine sh.M then
    (H.opening sh cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hma hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **After the commitment**, with one middle phase. -/
noncomputable def restSpecR (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6R Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtAll I SGood TGood sh x)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChainR H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact (extSpec sh _ x).mono (fun _ h ↦ h) (fun _ _ h _ ↦ h) le_rfl le_rfl le_rfl
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, he⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification of the stage-2 program** (`spec6`'s shape, from `PhaseSpecsR`). -/
noncomputable def spec6R (vk : Digest) (x : List UInt8) :
    Spec (prog6R Φ sh vk x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpecR H sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainR

end Lvm6

/-! ## The rider steps of `treeProgR` -/

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open scoped ENNReal NNReal

variable {σ β : Type} {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The claim a stretch joins with: the rider's start claim on its first stretch, its held claim after a crossing
(`joins`). -/
def bOf (D : Driver σ) (st : St σ) (s : Ride.Stretch) : E2 :=
  if s.k₀ = 0 then D.start s.r st.d else st.held s.r

/-- `Σ μ_j · Fr_j` over the riders joined so far. -/
def wOf (Fr : Ride.Rider → β → E2) (acts : List (Ride.Rider × E2)) (q : β) : E2 :=
  (acts.map fun a ↦ a.2 * Fr a.1 q).sum

/-- **The joins before a host round** (`joinSpec` per stretch, the ledger's `(1, 1)` each): from doom of "the host
claim is `Fh + Σ` over the riders joined so far, and each joining rider's claim is true" to doom of "the combined
claim is `Fh + Σ`" over the extended list. -/
noncomputable def joinsSpec [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (D : Driver σ) (st : St σ)
    (Fh : β → E2) (Fr : Ride.Rider → β → E2) (R : β → Prop) (he : (L₀ : ℝ≥0∞) * errG gJoin 1 + T ≤ εmax) :
    ∀ (ss : List Ride.Stretch) (c : E2) (acts : List (Ride.Rider × E2)),
    Spec (joins D st ss c acts)
      (Doomed C (fun q ↦ c = Fh q + wOf Fr acts q ∧ (∀ s ∈ ss, bOf D st s = Fr s.r q) ∧ R q))
      (fun res h ↦ Doomed C (fun q ↦ res.1 = Fh q + wOf Fr res.2 q ∧ R q) h) εmax T T
  | [], c, acts =>
    (Spec.ret (Post := fun (res : E2 × List (Ride.Rider × E2)) h ↦
      Doomed C (fun q ↦ res.1 = Fh q + wOf Fr res.2 q ∧ R q) h) (c, acts)).mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hR⟩ ↦ ⟨hc, by simp, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | s :: ss, c, acts =>
    ((RideS.joinSpec hst hcard (g := gJoin) (by norm_num) c (bOf D st s) (fun q ↦ Fh q + wOf Fr acts q)
        (Fr s.r) (fun q ↦ (∀ s' ∈ ss, bOf D st s' = Fr s'.r q) ∧ R q) he).mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hb, hss, hR⟩ ↦ ⟨hc, by
        intro s' hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact hb
        · exact hss s' hs', hR⟩)
      (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun μ ↦
    ((joinsSpec hst hcard D st Fh Fr R he ss (c + μ * bOf D st s) ((s.r, μ) :: acts)).mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hss, hR⟩ ↦ ⟨by
        rw [hc]; simp only [wOf, List.map_cons, List.sum_cons]; ring, hss, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

/-- **What a driver's end program must do** (package 2's end check, as a doom transfer): for the sub-chain `r`
ending at its point `pt`, with the driver invariant `DI`, the host's value `c = W + μ·Fr` becomes `W` after the
end values are read (`c + μ·endF`), for any side predicate `R`. Group by group within `εmax`. -/
def EndOK (D : Driver σ) (C : List Ev → Set β) (Fr : Ride.Rider → List E2 → β → E2) (DI : σ → β → Prop)
    (εmax T : ℝ≥0∞) : Prop :=
  ∀ (r : Ride.Rider) (pt : List E2) (d : σ) (W : β → E2) (μ c : E2) (R : β → Prop),
    Nonempty (Spec (D.endP r pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = W q + μ * Fr r pt q ∧ DI d q ∧ R q))
      (fun res h ↦ Doomed C (fun q ↦ res.1 = W q ∧ DI res.2 q ∧ R q) h) εmax T T)

/-- `Σ μ·Fr` over the sub-chains ending after a host round. -/
def endSum (Fr : Ride.Rider → List E2 → β → E2) (acts : List (Ride.Rider × E2)) (st : St σ)
    (ss : List Ride.Stretch) (q : β) : E2 :=
  (ss.map fun s ↦ muOf acts s.r * Fr s.r (st.pts s.r) q).sum

/-- **The ends after a host round** (`split_end` per sub-chain): from `c = W + Σ μ·Fr` over the ending sub-chains
to `c' = W`; the challenges bound so far (`pts`) are unchanged. -/
noncomputable def endsSpec (D : Driver σ) (Fr : Ride.Rider → List E2 → β → E2) (DI : σ → β → Prop)
    (hE : EndOK D C Fr DI εmax T) (acts : List (Ride.Rider × E2)) (W : β → E2) (R : β → Prop) :
    ∀ (ss : List Ride.Stretch) (c : E2) (st : St σ),
    Spec (ends D acts ss c st)
      (Doomed C (fun q ↦ c = W q + endSum Fr acts st ss q ∧ DI st.d q ∧ R q))
      (fun res h ↦ res.2.pts = st.pts ∧ Doomed C (fun q ↦ res.1 = W q ∧ DI res.2.d q ∧ R q) h) εmax T T
  | [], c, st =>
    (Spec.ret (Post := fun (res : E2 × St σ) h ↦
      res.2.pts = st.pts ∧ Doomed C (fun q ↦ res.1 = W q ∧ DI res.2.d q ∧ R q) h) (c, st)).mono
      (fun _ hd ↦ ⟨rfl, hd.mono fun q ⟨hc, hd', hR⟩ ↦ ⟨by simpa [endSum] using hc, hd', hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | s :: ss, c, st =>
    Spec.congr (by simp only [ends, bind_assoc, pure_bind]) <|
    ((hE s.r (st.pts s.r) st.d (fun q ↦ W q + endSum Fr acts st ss q) (muOf acts s.r) c R).some.mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hd', hR⟩ ↦ ⟨by
        rw [hc]; simp only [endSum, List.map_cons, List.sum_cons]; ring, hd', hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    ((endsSpec D Fr DI hE acts W R ss res.1 { st with d := res.2 }).mono
      (fun _ hd ↦ hd) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

/-- **The crossing at `closeR`** (`split_cross`, subtraction rule) in the program's `bsum`: from doom of "the host's
end value is `Fh + Σ μ·Fr` over the riders in flight" to doom of "the sent claims `bs` are the riders' and
`c + bsum` is the host's". No challenge, no group. -/
theorem cross_bsum {h : List Ev} (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2))
    (Fr : Ride.Rider → β → E2) (Fh : β → E2) (R : β → Prop) (c : E2) (bs : List E2)
    (hd : Doomed C (fun q ↦ c = Fh q + ((inflightAt P L).map fun s ↦ muOf acts s.r * Fr s.r q).sum ∧ R q) h) :
    Doomed C (fun q ↦ RideS.Claims ((inflightAt P L).map fun s ↦ (muOf acts s.r, Fr s.r)) bs q ∧
      c + bsum P L acts bs = Fh q ∧ R q) h := by
  have hw : ∀ q, ((inflightAt P L).map fun s ↦ muOf acts s.r * Fr s.r q).sum =
      RideS.wsum ((inflightAt P L).map fun s ↦ (muOf acts s.r, Fr s.r)) q := fun q ↦ by
    simp only [RideS.wsum, List.map_map]; rfl
  have hb : bsum P L acts bs = RideS.wsumB ((inflightAt P L).map fun s ↦ (muOf acts s.r, Fr s.r)) bs := by
    simp only [bsum, RideS.wsumB, List.zipWith_map_left]
  rw [hb]
  exact RideS.split_cross R Fh _ c bs (hd.mono fun q ⟨hc, hR⟩ ↦ ⟨by rw [hc, hw], hR⟩)

#print axioms Lvm6.rideSpec_seq
#print axioms Lvm6.prog6_toR
#print axioms Lvm6.spec6R
#print axioms joinsSpec
#print axioms endsSpec
#print axioms cross_bsum

end Lvm6.K.RideP
