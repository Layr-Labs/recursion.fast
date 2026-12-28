import PackedBundle0202
import Lvm6FSCert
import Lvm6PhBTyCheck
import PackedBundle0116Part1
import PackedBundle0171Part1
import Lvm6Ring

import PackedBundle0172Part1
import LvmWhirPathR
import PackedBundle0154

import PackedBundle0149
import PackedBundle0123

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

/-! ## The new phase statement and the good relation -/

/-- **The sponge batch's doom transfer** (§6.3, same shape as `Stmt.treeSpec`): from the sponge
relation `SGood x` (CB's `SpongeClaims`/`OutRel` placed on the stack, CD) to its slice and stack
claims. -/
def Stmt.spongeSpec6 (spongeProg : Shape → Hdr → VerifierProgram TreeOut)
    (SGood : Hdr → Stack → Prop) : Prop :=
  ∀ sh x, DoomSpec (spongeProg sh x) (SGood x) (fun o q ↦ o.Holds sh.M q)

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

section Chain

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) (sh : Shape)

end Chain

/-! ## The extractor's conjunct outside the doom (W2; X6b F-X6b-2/F-X6b-3)

The extractor (X5's `SFront6.goodL`) needs facts about the opening's challenges on every accepting
available log: every fold pair outside the MCA exceptional set of its word, the claim back through every
fold, the level transitions' agreement. An accepting available log runs the `ExtAll` branch of
`restSpec` (the doom branch rejects), where `extSpec` carried nothing about the opening. `spec6G` runs
the opening's unconditional specification there (`Stmt.openGood6`, no doom precondition), so `kcert6`'s
`Ext` is `ExtAll ∧ GW`. The doom branch and every group's escape are `spec6`'s. -/

/-- **T3 with the extractor's facts, indexed by the opening's claim** (RG): `Stmt.openGood6` whose
facts may name the claim `cl` the opening was run on, so the extractor can match them with the ring
phase's output. W1's `openGood_W1` proves it for `GWDc sh cl h` (`GWD` with the existential `cl`
replaced by the parameter: its proof's witness is already `cl`). -/
def Stmt.openGoodC (GWc : Shape → StackClaim6 → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWc sh cl h) εI 0 0)

section ChainG

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
  (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape)

end ChainG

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

/-- **A fold round** from lane `a`: `E(4)`, `G(g)` (`α`), `D(1)` (`β`); 27 lanes. -/
def layRound (g a : ℕ) : List OEv := bl (layItems [.E 4, .G g, .D 1] a)

/-- `ℓ` fold rounds from lane `a`. -/
def layRounds (g : ℕ) : ℕ → ℕ → List OEv
  | 0, _ => []
  | ℓ + 1, a => layRound g a ++ layRounds g ℓ (a + 27)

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

/-- The positions a list of `K` cells holds. -/
def posOf (M : Mem) (ps : List Cell) : List ℕ := ps.map fun x ↦ kToNat (kv M x)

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

theorem ops_K (n : ℕ) : opsOf L [.K n] = List.replicate n .rd := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_rd]
  simp [Lvm6.PO]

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

end Lvm6.QK

end ScopeLvm6QKFollow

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

end Lvm6

namespace Lvm6.Q

open Lvm.QLink

/-- The openings of `P17`'s plan. -/
def opensP17 : List Open6Q := opens6 (lvOf Lvm6.P17) (itsOf Lvm6.P17)

end Lvm6.Q

end ScopeLvm6QLinkP17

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

end Lvm6.Node

end ScopeLvm6NodeStmt
