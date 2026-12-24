-- (DIET: `checks_G` and `caps_KS13_P20`, used nowhere, moved verbatim to `lean-s1-parked/LvmScheduleOff.lean`.)
import PackedBundle0006

/-!
# The `S`-proof schedule (BLUEPRINT §2.3; `ref/params.py`, `schedule`, `queries`)

The schedule is the static list of the verifier's items, a function of the parameter record:

* `read m`: the prover sends `m` `E` scalars (24 B each) in the body of π;
* `cap c r`: the prover sends the cap of commitment `r`, its `2^c` nodes of 32 B;
* `sample`: one Fiat–Shamir query `st ‖ pending`, its answer the new state, its lanes 0–2 the
  challenge (an `E` element);
* `positions r`: `⌈t/8⌉` Fiat–Shamir queries (the first absorbs what is pending: the cap or the
  final without grinding, nothing with it), each answer giving 8 positions of `height` bits, low
  first;
* `opening r`: per position a leaf query (the row) and `path` node queries (`left ‖ right`), the
  siblings read from π bottom-up.

It is the single source for `V_S`'s driver (`LvmDriver`), the decision `F` (`LvmDecide`), the
circuit, the extractor and the prover. Every count and size below is computed from it
(`Tally`), and the `decide +kernel` checks at the end are WP-0's frozen numbers (`ref/sizes.md`,
BLUEPRINT §11 A11). The order of the phases and their items is `params.py`'s `schedule`
transcribed item for item (its protocol helpers `sumcheck`, `keccak`, `ring_switch`, `gp_gkr`,
`whir` are `sumcheckI`, `keccakI`, `smp ringStages`, `gpI`, `whirI`); the CH and KS link phases
are WP-0's [model] that WP-8 may change.

**Query classes and lengths** (BLUEPRINT §2.2). `q₀` is 7 bytes, the seed `32 + headerBytes − 8`,
an FS query `32 + pending`, a leaf query the row's occupied words (`Level.row`: 464 B for
`C_main`'s root at `P20`, 280 B for `C_rec`'s, 384 B for the later levels), a node query 64 B. The **length
rule** (`lengthRule`) says that an entry is classified by its length alone.

**Grinding** (PI-GRIND, `Params.grind = g > 0`): each WHIR level has `sample, read 1, sample`
between its cap (or final) and its positions (`grindI`). The first sample (the separator) absorbs
the cap or the final, so an FS query of `32 + 32·2^c` or `32 + 24·2^κ` B; the `read 1` is the
nonce, absorbed by the second sample (the PoW challenge, a 56 B FS query, whose top `g` bits must
be zero); the positions' first query then has nothing pending (32 B). With `g = 0` the schedule is
v1's, item for item.
-/

set_option autoImplicit false

namespace Lvm

/-- The two commitments. -/
inductive Com where
  /-- `C_main`: the chain table and every other table but the stream. -/
  | main
  /-- `C_rec`: the stream columns and `σ'`. -/
  | crec
  deriving DecidableEq, Repr, Inhabited

/-- A queried oracle: a commitment and a WHIR level. -/
structure Ref where
  /-- The commitment. -/
  com : Com
  /-- The level. -/
  lv : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An item of the schedule. -/
inductive Item where
  /-- The prover sends `m` `E` scalars. -/
  | read (m : Nat)
  /-- The prover sends the `2^c` cap nodes of the oracle `r`. -/
  | cap (c : Nat) (r : Ref)
  /-- One Fiat–Shamir challenge. -/
  | sample
  /-- The positions of the oracle `r`. -/
  | positions (r : Ref)
  /-- The openings of the oracle `r` at its positions. -/
  | opening (r : Ref)
  /-- The prover sends `m` scalars of `w` bytes each (lvm2 S2GF: `w = 16` an `E2` scalar, re then im; `w = 8` a
  nonce, one `K` word). -/
  | readW (m w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An `E2`-stage read (`readW`). -/
def Item.isW : Item → Bool
  | .readW _ _ => true
  | _ => false

/-- No `readW` among the items (the `S2GM` driver proofs' premise). -/
def noWB (its : List Item) : Bool := its.all fun it => !it.isW

/-- The phases of the schedule, in order (`params.py`, `s.at`). -/
inductive Phase where
  | commit | bus | tables | tape | wire | ks | ksLink | openRec | openMain
  deriving DecidableEq, Repr, Inhabited

/-- The levels of a commitment. -/
def Params.levels (p : Params) : Com → List Level
  | .main => p.mainLevels
  | .crec => p.recLevels

/-- The level an oracle reference names. -/
def Params.level (p : Params) (r : Ref) : Level := (p.levels r.com).getD r.lv default

/-! ## Builders (the protocol helpers of `params.py`'s `Sched`) -/

/-- `read m`, nothing when `m = 0` (`Sched.read`). -/
def rd (m : Nat) : List Item := if m = 0 then [] else [.read m]

/-- `n` samples. -/
def smp (n : Nat) : List Item := List.replicate n .sample

/-- A sumcheck of `rounds` rounds with `d` scalars per round (`Sched.sumcheck`). -/
def sumcheckI (rounds d : Nat) : List Item := (List.replicate rounds (rd d ++ [.sample])).flatten

/-- One layer of the Keccak GKR (`Sched.keccak`, the loop body): the product polynomial, its
point, the pack rounds (equality mode, 2 scalars), the local rounds (3 scalars), `t`, `β`. -/
def keccakLayerI (point : Nat) : List Item :=
  List.flatten [rd productBits, smp 1, sumcheckI point 2, sumcheckI localBits 3, rd 3, smp 1]

/-- `verify_keccak` after the caller's 25 lanes (`Sched.keccak`; leanVM `keccak.rs`). -/
def keccakI (logSteps : Nat) : List Item :=
  List.flatten [smp (segmentBits + laneBits), rd 1,
    (List.replicate gkrDepth (keccakLayerI (logSteps - packBits + segmentBits))).flatten,
    sumcheckI slotLog 2, rd 1, sumcheckI packBits 2, sumcheckI slotLog 2, rd kBits]

/-- **The tape's GKR** (lvm2 BLUEPRINT2 §1.2 T2, §2.2; FRZ-0): leanVM's `verify_keccak` with
`Shape { logSteps, 24 }`, one segment: the five lane samples (no segment sample, no committed-output
read), then 24 layers of `logSteps − 4` pack rounds, and no openings. -/
def tapeLayersI (logSteps : Nat) : List Item :=
  smp laneBits ++ (List.replicate tapeDepth (keccakLayerI (logSteps - packBits))).flatten

/-- The layers of the grand-product GKR (`Sched.gp_gkr`; leanVM `gkrLayers`): one level when the
remaining depth is odd, two otherwise; per step a combiner, `point` equality-mode rounds of
`2^step` scalars, the three children's `3 · 2^step` scalars and `step` challenges. -/
def gpLayersI : (fuel layer point : Nat) → List Item
  | 0, _, _ => []
  | fuel + 1, layer, point =>
    if layer = 0 then [] else
      let step := if layer % 2 = 1 then 1 else 2
      List.flatten [smp 1, (List.replicate point (rd (2 ^ step) ++ smp 1)).flatten,
        rd (3 * 2 ^ step), smp step] ++ gpLayersI fuel (layer - step) (point + step)

/-- `verify_gkr_grand_products(depth)`: the two roots, then the layers. -/
def gpI (depth : Nat) : List Item := rd 2 ++ gpLayersI depth depth 0

/-- The tail rounds of the final WHIR level: `n` samples with a round polynomial (2 scalars)
between consecutive ones. -/
def tailI : Nat → List Item
  | 0 => []
  | 1 => [.sample]
  | n + 2 => .sample :: .read 2 :: tailI (n + 1)

/-- A level's proof of work of `g` bits (PI-GRIND; LvmWhirProg `grindPre`, `powCheck`): the
separating challenge, the nonce, the PoW challenge; nothing at `g = 0`. -/
def grindI (g : Nat) : List Item := if g = 0 then [] else [.sample, .read 1, .sample]

/-- One WHIR level (`Sched.whir`, the loop body; leanVM `whirLevels` without OOD; the proof of work
as `grindI g`): fold rounds, the next cap or the final polynomial, the proof of work, positions,
`λ`, openings, the intro round, and on the final level the tail. -/
def levelI (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩]),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]

/-- The levels of a WHIR opening. -/
def whirLevelsI (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelI com finalLog g L none
  | L :: N :: rest => levelI com finalLog g L (some N) ++ whirLevelsI com finalLog g (N :: rest)

/-- **One WHIR level with an out-of-domain sample** (lvm2 JB-VQP; `LvmWhirProgJ.whirLevelsJ`, JB-L
§3): as `levelI`, and on a level with a next commitment, right after the next cap, the OOD point
(`κ` samples, `κ` the folded message's variables), its answer (`rd 1`) and its intro polynomial
(`rd 2`), before the proof of work. -/
def levelIJ (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩] ++ smp L.kappa ++ rd 1 ++ rd 2),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]

/-- The levels of a WHIR opening with OOD samples. -/
def whirLevelsIJ (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelIJ com finalLog g L none
  | L :: N :: rest => levelIJ com finalLog g L (some N) ++ whirLevelsIJ com finalLog g (N :: rest)

/-- `verify_whir` with OOD samples (`verifyWhirJ`, `ood = true`). -/
def whirIJ (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsIJ com finalLog g levels

/-- `verify_whir`: the initial round (2 scalars), then the levels (`g` PoW bits each). -/
def whirI (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsI com finalLog g levels

/-! ## The `E2` front's builders (stage `S2GF`; E2F-V's, folded from `LvmScheduleF`) -/

/-- Bytes of an `E2` scalar. -/
def e2Bytes : Nat := 16

/-- Bytes of a nonce. -/
def nonceBytes : Nat := 8

/-- `m` `E2` scalars, nothing when `m = 0`. -/
def rdE2 (m : Nat) : List Item := if m = 0 then [] else [.readW m e2Bytes]

/-- **A ground `E2` challenge**: its nonce, then the sample. -/
def gsmp : List Item := [.readW 1 nonceBytes, .sample]

/-- `n` ground challenges. -/
def gsmpN (n : Nat) : List Item := (List.replicate n gsmp).flatten

/-- The separator (one `E` sample, its value unused). -/
def sepI : List Item := [.sample]

/-- A sumcheck at `E2`: per round `d` scalars, then a ground challenge. -/
def sumcheckE2I (rounds d : Nat) : List Item := (List.replicate rounds (rdE2 d ++ gsmp)).flatten

/-- One layer of the Keccak GKR at `E2`. -/
def keccakLayerE2I (point : Nat) : List Item :=
  List.flatten [rdE2 productBits, sepI, gsmp, sumcheckE2I point 2, sumcheckE2I localBits 3, rdE2 3, gsmp]

/-- The tape's GKR at `E2` (`24 × 1`): five lane coordinates, 24 layers. -/
def tapeLayersE2I (logSteps : Nat) : List Item :=
  gsmpN laneBits ++ (List.replicate tapeDepth (keccakLayerE2I (logSteps - packBits))).flatten

/-- `verify_keccak` (`12 × 2`) at `E2` after the caller's 25 scalars. -/
def keccakE2I (logSteps : Nat) : List Item :=
  List.flatten [gsmpN (segmentBits + laneBits), rdE2 1,
    (List.replicate gkrDepth (keccakLayerE2I (logSteps - packBits + segmentBits))).flatten,
    sumcheckE2I slotLog 2, rdE2 1, sumcheckE2I packBits 2, sumcheckE2I slotLog 2, rdE2 kBits]

/-- The row switch's `E3` samples (`2^7` rows). -/
def rowSwitchStages : Nat := 7

/-- **The phases of `S2GF`** (E2F-V's `phasesF`; `p.accV`: A23's variables, 44 at `S2GF`): the root OOD pin after
`C_main`'s cap (`ν` `E3` samples, one `E3` read); the typed phase of amendment 1 (`τ` 20, `ω`, the zerocheck, 6
values, `γ`, the wiring, 8 matrix and 4 region values, the relayout, `v_R`, `κ` (3), `h` (`accV + 1`), `t`, the
zero scalar, the mini-bus); the tape, wire, `KS` and `KS` link at `E2` with ground challenges and the two row
switches (7 `E3` samples each). -/
def phasesS2GF (p : Params) : List (Phase × List Item) :=
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩] ++ smp p.nuMain ++ rd 1),
   (.bus, List.flatten [smp 20, smp 1, sumcheckI 20 2, rd 6, smp 1, sumcheckI 21 2, rd 8, rd 4,
     sumcheckI 19 2, rd 1, smp 3, rd (p.accV + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth,
     rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [sepI, gsmpN p.logN, rdE2 lanes, tapeLayersE2I p.logN]),
   (.wire, List.flatten [sumcheckE2I p.logN 2, rdE2 1, sumcheckE2I 2 2, rdE2 kBits, smp rowSwitchStages]),
   (.ks, List.flatten [gsmpN p.ksLog, rdE2 lanes, keccakE2I p.ksLog, smp rowSwitchStages]),
   (.ksLink, List.flatten [gsmpN (p.ksLog + laneBits), sumcheckE2I p.ksLog 2, rdE2 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]

/-- **The phase `bus` at `S2GT`** (lvm2 S2GT, GT-L; `s2gt.py`'s `typed_items`, S2GT amendments 1–2): the zerocheck,
wiring, relayout and A23 at `E2` (16-B scalars, one 8-B nonce per `E2` challenge, the separator first: `τ` 20, `ω`,
20 rounds of 2, the 9 values, `γ`, 21 rounds of 2, 12 matrix and 4 region values, 19 rounds of 2, `v_R`, `κ` 4,
`h` (`accV + 1`), `t`, the zero scalar), then the mini-bus at `E3` as `S2GF`. -/
def busT (p : Params) : List Item :=
  List.flatten [sepI, gsmpN 20, gsmp, sumcheckE2I 20 2, rdE2 9, gsmp, sumcheckE2I 21 2, rdE2 12, rdE2 4,
    sumcheckE2I 19 2, rdE2 1, gsmpN 4, rdE2 (p.accV + 1), gsmp, rdE2 1,
    smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]

/-- **The phases of `S2GT`**: `S2GF`'s with the phase `bus` (index 1) replaced by `busT p`; the commit with the pin,
the tables, the `E2` front and the opening are `S2GF`'s item for item. -/
def phasesS2GT (p : Params) : List (Phase × List Item) := (phasesS2GF p).set 1 (.bus, busT p)

/-- **The tape at `S2GU`** (lvm2 U-TAPE, `ref/utape.py`'s `CHtape`; BLUEPRINT2 §1.2 at `E2`, R-BP2's B1 order): the
separator, `r_0 … r_{logN−1}` (ground challenges), the `2·25` scalars `a_0 … a_24` (`a_l`, `l < 4`: `D`'s word claims)
then `b_0 … b_24` (the `Y` block's word claims), `r_logN` (one more ground challenge), then the depth-24 GKR of
`Shape {logN + 1, 24}` (the tape's chain half and sponge half: `2^(logN+1)` rows). -/
def tapeU (p : Params) : List Item :=
  List.flatten [sepI, gsmpN p.logN, rdE2 (2 * lanes), gsmp, tapeLayersE2I (p.logN + 1)]

/-- **One slot reduction at `E2`** (U-TAPE's `T4`): `rounds` slot rounds of degree 2, the 64 slices, the row switch
(`rowSwitchStages` `E3` samples, no nonce). -/
def slotRedI (rounds : Nat) : List Item := List.flatten [sumcheckE2I rounds 2, rdE2 kBits, smp rowSwitchStages]

/-- **The wire at `S2GU`** (`ref/utape.py`'s `CHwire`): the wire sumcheck over the `logN` row variables (degree 2), the
three values `g_D, g_Y, g_M`, then the three slot reductions: `D` (2 lane bits), `Y` (`laneBits`: the `Y` block's 32
slots) and `M` (`laneBits`: the stream block's 32 columns). -/
def wireU (p : Params) : List Item :=
  List.flatten [sumcheckE2I p.logN 2, rdE2 3, slotRedI 2, slotRedI laneBits, slotRedI laneBits]

/-- **The phases of `S2GU`** (lvm2 U-TAPE, Lean stage `3`): `S2GT`'s commit (with the pin), `bus` and `tables`, then
the merged tape `tapeU p` and the wire `wireU p`, then `C_main`'s opening; the phases `KS` and `KS` link are gone. -/
def phasesS2GU (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 3 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7

/-- **The phases of `S2GL`** (lvm2 MB-LIN, Lean stage `3` with `p.mbLin`): `S2GU`'s without the phase `tables` (the
mini-bus's `ξ`, table rounds and column evaluations are gone; its three final GKR claims join `C_main`'s opening as
`K`-linear claims): the commit (with the pin), `bus`, the merged tape, the wire, `C_main`'s opening. -/
def phasesS2GL (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 2 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7

/-! ## The schedule -/

/-- **The phases with their items** (`params.py`, `schedule`). The table phase ends with A23's
accumulator fold (BLUEPRINT §12.3, "phase 3b"): `κ` (`accLog` samples), the line polynomial's
`accVars + 1` coefficients, `t`, one zero scalar. lvm2 stage S2 (BLUEPRINT2 §2.2, FRZ-0): v1's `CH`
and `CH` link phases are replaced by the **tape** (T1: the instance point `r`, the 25 output
scalars; T2: the depth-24 GKR) and the **wire** (T3: the wiring sumcheck over the `logN` row
variables and `g_D`; T4: `D`'s slot reduction over the two lane bits, the 64 slices, the ring
switch); T5 sends nothing.

lvm2 roll 8 (B1, the typed bus-free backend; B-DES §1.2, `LvmTypedVSched.phasesT`, `scheduleT_eq`): the phase
`bus` carries the typed phases — the zerocheck (`τ`, 20 equality-mode rounds of 2 scalars, `a*, b*, c*`), the
wiring (`γ`, 21 rounds of 2, the 4 matrix and 4 region values), the `S_flat` relayout (19 rounds of 2, `v_R`), A23
at `Φ_Q` (`κ` (2), `h` (`accVars + 1 = 44`), `t`, the zero scalar) — and the mini-bus's grand product (`α`, `β`, depth
`busDepth`, `leafdecReads`); the phase `tables` is the mini-bus's table sumcheck (`ξ`, `tableRounds` rounds of 3,
`tableEvals`).

lvm2 roll 11 (M′, R11-E `S2GM`): **one commitment**. `C_rec` is merged into `C_main` (its content is `C_main`'s
stream block `S`, `LvmDecideV0.layout0`): the commit phase sends `C_main`'s cap alone and there is no `openRec`
phase (the constructor stays, the list has no such phase); every claim is opened by `openMain`. -/
def phases (p : Params) : List (Phase × List Item) :=
  if p.stage = 1 then phasesS2GF p else if p.stage = 2 then phasesS2GT p else
  if p.stage = 3 then (if p.mbLin then phasesS2GL p else phasesS2GU p) else
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩]),
   (.bus, List.flatten [smp 20, sumcheckI 20 2, rd 3, smp 1, sumcheckI 21 2, rd 4, rd 4, sumcheckI 19 2, rd 1,
     smp 2, rd (accVars + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [smp p.logN, rd lanes, tapeLayersI p.logN]),
   (.wire, List.flatten [sumcheckI p.logN 2, rd 1, sumcheckI 2 2, rd kBits, smp ringStages]),
   (.ks, List.flatten [smp p.ksLog, rd lanes, keccakI p.ksLog, smp ringStages]),
   (.ksLink, List.flatten [smp (p.ksLog + laneBits), sumcheckI p.ksLog 2, rd 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]

/-- **The schedule**: the items of every phase, in order. -/
def schedule (p : Params) : List Item := (phases p).flatMap (·.2)

/-- Positions queries of an oracle: `⌈t / 8⌉`. -/
def Level.nPosQ (L : Level) : Nat := (L.t + positionsPerAnswer - 1) / positionsPerAnswer

/-- The seed's length: the salt `a₀` and the header from byte 8. -/
def seedLen : Nat := 32 + headerBytes - 8

/-! ## Counting (`params.py`, `queries`, `body_bytes`, `build`) -/

/-- Everything counted in one pass over the items. `trace` is `Σ (8 + |q| + 32)` over the
entries so far (the bytes of `traceBytes`), `words` is `Σ (5 + ⌈|q|/8⌉)` (the extractor output's
words for the trace), `sign` is `Σ (4 + |q|)` (the SIGN request body). -/
structure Tally where
  /-- Message bytes read since the last FS query. -/
  pend : Nat := 0
  /-- Trace entries so far. -/
  entries : Nat := 0
  /-- FS queries. -/
  nFS : Nat := 0
  /-- Positions queries (a subset of the FS queries). -/
  nPos : Nat := 0
  /-- Leaf queries. -/
  nLeaf : Nat := 0
  /-- Node queries. -/
  nNode : Nat := 0
  /-- `E` scalars read. -/
  nScalars : Nat := 0
  /-- Bytes of `traceBytes`. -/
  trace : Nat := 0
  /-- The longest query. -/
  maxQ : Nat := 0
  /-- The distinct FS query lengths, ascending. -/
  fsLens : List Nat := []
  /-- Body bytes: scalars. -/
  bScalars : Nat := 0
  /-- Body bytes: caps. -/
  bCaps : Nat := 0
  /-- Body bytes: rows. -/
  bRows : Nat := 0
  /-- Body bytes: siblings. -/
  bSibs : Nat := 0
  /-- `Σ (4 + |q|)`. -/
  sign : Nat := 0
  /-- `Σ (5 + ⌈|q|/8⌉)`. -/
  words : Nat := 0
  /-- No `opening` follows unabsorbed messages. -/
  pendOk : Bool := true
  deriving Repr, Inhabited

/-- Insert into an ascending list without duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

/-- One entry of `n` queries of `len` bytes each. -/
def Tally.entry (s : Tally) (n len : Nat) : Tally :=
  { s with entries := s.entries + n, trace := s.trace + n * (40 + len), maxQ := max s.maxQ len,
           sign := s.sign + n * (4 + len), words := s.words + n * (5 + (len + 7) / 8) }

/-- One FS query absorbing the pending bytes. -/
def Tally.fs (s : Tally) : Tally :=
  let len := 32 + s.pend
  { s.entry 1 len with nFS := s.nFS + 1, pend := 0, fsLens := insertSorted len s.fsLens }

/-- The tally after one item. -/
def Tally.step (p : Params) (s : Tally) : Item → Tally
  | .readW m w => { s with pend := s.pend + w * m, nScalars := s.nScalars + m, bScalars := s.bScalars + w * m }
  | .read m => { s with pend := s.pend + eBytes * m, nScalars := s.nScalars + m,
                        bScalars := s.bScalars + eBytes * m }
  | .cap c _ => { s with pend := s.pend + nodeBytes * 2 ^ c, bCaps := s.bCaps + nodeBytes * 2 ^ c }
  | .sample => s.fs
  | .positions r =>
    let n := (p.level r).nPosQ
    let s := s.fs
    let s := { s.entry (n - 1) 32 with nFS := s.nFS + (n - 1), nPos := s.nPos + n }
    if n ≥ 2 then { s with fsLens := insertSorted 32 s.fsLens } else s
  | .opening r =>
    let L := p.level r
    let s := (s.entry L.t L.row).entry (L.t * L.path) 64
    { s with nLeaf := s.nLeaf + L.t, nNode := s.nNode + L.t * L.path,
             bRows := s.bRows + L.t * L.row, bSibs := s.bSibs + L.t * L.path * nodeBytes,
             pendOk := s.pendOk && s.pend == 0 }

/-- The tally after `q₀` and the seed. -/
def Tally.init : Tally := ((({} : Tally).entry 1 7).entry 1 seedLen)

/-- The tally after `q₀` and the seed at `p` (`seedLenP p`; `= Tally.init` at stage `0`). -/
def Tally.initP (p : Params) : Tally := ((({} : Tally).entry 1 7).entry 1 (seedLenP p))

/-- The tally of a list of items from `s`. -/
def Tally.run (p : Params) (s : Tally) (items : List Item) : Tally := items.foldl (Tally.step p) s

/-- **The tally of the whole schedule.** -/
def tally (p : Params) : Tally := Tally.run p (Tally.initP p) (schedule p)

/-- **`qS`**, the oracle queries of `V_S` on every accepting path: `q₀`, the seed, the FS
queries, the leaf and the node queries. -/
def qS (p : Params) : Nat := (tally p).entries

/-- **`piSize`**: header and body (scalars, caps, rows, siblings). -/
def piSize (p : Params) : Nat :=
  let t := tally p
  headerBytesP p + t.bScalars + t.bCaps + t.bRows + t.bSibs

/-- The hashed length `L = |tagTrace ‖ traceBytes|`. -/
def hashedLen (p : Params) : Nat := 1 + (tally p).trace

/-- **`T`**: the stream's length in lanes, `L / 8` (lane alignment, BLUEPRINT §2.2). -/
def streamLanes (p : Params) : Nat := hashedLen p / 8

/-- The stream capacity of `C_rec`: `17 · 2^recRowsLog` lanes. -/
def streamCap (p : Params) : Nat := recStreamCols * 2 ^ p.recRowsLog

/-- Keccak-256 sponge blocks of the trace digest: `⌊L / 136⌋ + 1`. -/
def spongeBlocks (p : Params) : Nat := hashedLen p / 136 + 1

/-- The signed file (FORMAT.md): `8 + |π| + 8 + |traceBytes| + 8 + 4768`. -/
def fileSize (p : Params) : Nat := 8 + piSize p + 8 + (tally p).trace + 8 + 4768

/-- The extractor's output words for a node (`Extractor.lean:54-60`): `9`, the left child
(`1 + ⌈|π|/8⌉`, `1 + Σ (5 + ⌈|q|/8⌉)`, 597 for the signature) and the right `W` leaf (606). -/
def eOutWords (p : Params) : Nat :=
  9 + ((1 + (piSize p + 7) / 8) + (1 + (tally p).words) + 597) + ((1 + (1 + 48 + 7) / 8) + 1 + 597)

/-- **The length rule** (BLUEPRINT §2.2): every query but `q₀` is a whole number of lanes; no FS
query has the length of a node (64) or a leaf (a row); the seed's length is no other query's. -/
def lengthRule (p : Params) : Bool :=
  let t := tally p
  let rows := (p.mainLevels ++ p.recLevels).map Level.row
  let forbidden := 64 :: rows
  t.pendOk && t.fsLens.all (fun l => l % 8 == 0 && !forbidden.contains l && l != seedLenP p) &&
    (64 :: rows).all (fun l => l % 8 == 0 && l != seedLenP p) && seedLenP p % 8 == 0 &&
    seedLenP p != 7 && hashedLen p % 8 == 0

/-- The first trace entry of each phase that has one: its index and its byte offset in
`tagTrace ‖ traceBytes` (`sizes.md`, Stream offsets). -/
def phaseFirst (p : Params) : List (Phase × Nat × Nat) :=
  ((phases p).foldl (fun (acc : Tally × List (Phase × Nat × Nat)) ph =>
    let s' := Tally.run p acc.1 ph.2
    (s', if s'.entries > acc.1.entries then acc.2 ++ [(ph.1, acc.1.entries, 1 + acc.1.trace)]
      else acc.2)) (Tally.initP p, [])).2

/-! ## The query sequence (for tests and offsets; `params.py`, `queries`) -/

/-- The query classes. -/
inductive QClass where
  | q0 | seed | fs | leaf | node
  deriving DecidableEq, Repr, Inhabited

/-- The queries of one item from the pending bytes: their classes and lengths. -/
def itemQueries (p : Params) (pend : Nat) : Item → List (QClass × Nat)
  | .read _ | .cap _ _ | .readW _ _ => []
  | .sample => [(.fs, 32 + pend)]
  | .positions r => (.fs, 32 + pend) :: List.replicate ((p.level r).nPosQ - 1) (.fs, 32)
  | .opening r =>
    let L := p.level r
    (List.replicate L.t ((.leaf, L.row) :: List.replicate L.path (.node, 64))).flatten

/-- Pending bytes after an item. -/
def pendAfter (pend : Nat) : Item → Nat
  | .read m => pend + eBytes * m
  | .readW m w => pend + w * m
  | .cap c _ => pend + nodeBytes * 2 ^ c
  | _ => 0

/-- **The query sequence** of `V_S` on an accepting path: classes and lengths, in order. -/
def queryList (p : Params) : List (QClass × Nat) :=
  [(.q0, 7), (.seed, seedLenP p)] ++
    ((schedule p).foldl (fun (acc : Nat × Array (QClass × Nat)) it =>
      (pendAfter acc.1 it, acc.2 ++ (itemQueries p acc.1 it).toArray)) (0, #[])).2.toList

/-! ## Checks against the frozen numbers (lvm2 FRZ-0: `docs/lvm2/ref/sizes.md`, `params.py --check`; exact given the [model] record) -/

/-! Proof help (GOLF-DEC3): the kernel reduces `max acc len` on the tally's running maximum to the unevaluated
`acc` term and re-reduces the whole chain at the next step (quadratic: 22 of the 30 M heartbeats of `checks_P20`).
`a + (b - a)` is `max a b` and reduces to a literal (`Nat.add`, `Nat.sub`), so `maxQF` walks the items once. -/

/-- `max a b` as `Nat` arithmetic (proof help). -/
private def mxN (a b : Nat) : Nat := Nat.add a (Nat.sub b a)

private theorem mxN_eq (a b : Nat) : mxN a b = max a b := by
  unfold mxN; show a + (b - a) = max a b; omega

/-- The tally's `maxQ` after the items, from the pending bytes `pend` and the maximum `mq` (proof help). -/
private def maxQF (p : Params) : Nat → Nat → List Item → Nat
  | _, mq, [] => mq
  | pend, mq, .read m :: r => maxQF p (pend + eBytes * m) mq r
  | pend, mq, .readW m w :: r => maxQF p (pend + w * m) mq r
  | pend, mq, .cap c _ :: r => maxQF p (pend + nodeBytes * 2 ^ c) mq r
  | pend, mq, .sample :: r => maxQF p 0 (mxN mq (32 + pend)) r
  | pend, mq, .positions _ :: r => maxQF p 0 (mxN (mxN mq (32 + pend)) 32) r
  | pend, mq, .opening ref :: r => maxQF p pend (mxN (mxN mq (p.level ref).row) 64) r

private theorem run_maxQ (p : Params) : ∀ (items : List Item) (s : Tally),
    (Tally.run p s items).maxQ = maxQF p s.pend s.maxQ items
  | [], _ => rfl
  | it :: its, s => by
    rw [Tally.run, List.foldl_cons, ← Tally.run, run_maxQ p its]
    cases it with
    | read m => rfl
    | readW m w => rfl
    | cap c r => rfl
    | sample => rw [maxQF, mxN_eq]; rfl
    | positions r =>
      rw [maxQF, mxN_eq, mxN_eq]
      simp only [Tally.step]
      split <;> rfl
    | opening r => rw [maxQF, mxN_eq, mxN_eq]; rfl

private theorem tally_maxQ (p : Params) : (tally p).maxQ = maxQF p (Tally.initP p).pend (Tally.initP p).maxQ (schedule p) :=
  run_maxQ p _ _

/-- `insertSorted` with `Nat.blt`/`Nat.beq` tests (proof help). -/
private def insF (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => bif Nat.blt x y then x :: y :: ys else bif Nat.beq x y then y :: ys else y :: insF x ys

private theorem insF_eq (x : Nat) : ∀ l, insF x l = insertSorted x l
  | [] => rfl
  | y :: ys => by
    rw [insF, insertSorted, insF_eq x ys]
    by_cases h1 : x < y
    · rw [if_pos h1, show Nat.blt x y = true from Nat.blt_eq.mpr h1, Bool.cond_true]
    · rw [if_neg h1, show Nat.blt x y = false from Bool.eq_false_iff.mpr (fun h => h1 (Nat.blt_eq.mp h)),
        Bool.cond_false]
      by_cases h2 : x = y
      · rw [if_pos h2, show Nat.beq x y = true from Nat.beq_eq.mpr h2, Bool.cond_true]
      · rw [if_neg h2, show Nat.beq x y = false from Bool.eq_false_iff.mpr (fun h => h2 (Nat.beq_eq.mp h)),
          Bool.cond_false]

/-- The tally's `fsLens` after the items, from the pending bytes `pend` and the lengths `ls` (proof help). -/
private def fsLensF (p : Params) : Nat → List Nat → List Item → List Nat
  | _, ls, [] => ls
  | pend, ls, .read m :: r => fsLensF p (pend + eBytes * m) ls r
  | pend, ls, .readW m w :: r => fsLensF p (pend + w * m) ls r
  | pend, ls, .cap c _ :: r => fsLensF p (pend + nodeBytes * 2 ^ c) ls r
  | pend, ls, .sample :: r => fsLensF p 0 (insF (32 + pend) ls) r
  | pend, ls, .positions ref :: r =>
    fsLensF p 0 (bif Nat.ble 2 (p.level ref).nPosQ then insF 32 (insF (32 + pend) ls) else insF (32 + pend) ls) r
  | pend, ls, .opening _ :: r => fsLensF p pend ls r

private theorem run_fsLens (p : Params) : ∀ (items : List Item) (s : Tally),
    (Tally.run p s items).fsLens = fsLensF p s.pend s.fsLens items
  | [], _ => rfl
  | it :: its, s => by
    rw [Tally.run, List.foldl_cons, ← Tally.run, run_fsLens p its]
    cases it with
    | read m => rfl
    | readW m w => rfl
    | cap c r => rfl
    | sample => rw [fsLensF, insF_eq]; rfl
    | positions r =>
      rw [fsLensF, insF_eq, insF_eq]
      simp only [Tally.step]
      by_cases h : 2 ≤ (p.level r).nPosQ
      · rw [if_pos h, show Nat.ble 2 (p.level r).nPosQ = true from Nat.ble_eq.mpr h, Bool.cond_true]; rfl
      · rw [if_neg h, show Nat.ble 2 (p.level r).nPosQ = false from
          Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)), Bool.cond_false]; rfl
    | opening r => rw [fsLensF]; rfl

private theorem tally_fsLens (p : Params) :
    (tally p).fsLens = fsLensF p (Tally.initP p).pend (Tally.initP p).fsLens (schedule p) :=
  run_fsLens p _ _

set_option maxRecDepth 100000 in
/-- All the `P20` checks below in one kernel check, so that `tally P20` is evaluated once
(BS-1: the eight separate checks took 16 s of kernel time, the two combined 7 s). -/
private theorem checks_P20 : (qS P20 = 3895 ∧ (tally P20).nFS = 1337 ∧ (tally P20).nLeaf = 250 ∧
    (tally P20).nNode = 2306 ∧ (tally P20).nPos = 33 ∧ (tally P20).nScalars = 5879) ∧
    (piSize P20 = 332336 ∧ (tally P20).bScalars = 141096 ∧
    (tally P20).bCaps = 16384 ∧ (tally P20).bRows = 95080 ∧ (tally P20).bSibs = 73792 ∧
    hashedLen P20 = 604744 ∧ streamLanes P20 = 75593 ∧ streamCap P20 = 278528 ∧
    spongeBlocks P20 = 4447) ∧
    (fileSize P20 = 941871 ∧ (tally P20).sign = 464523 ∧
    eOutWords P20 = 118349 ∧ (tally P20).maxQ = 15224 ∧ seedLen = 6008) ∧
    (lengthRule P20 = true ∧ (tally P20).fsLens =
    [32, 56, 80, 104, 128, 272, 320, 632, 1088, 1160, 1184, 1568, 4176, 8224, 12368, 15224]) ∧
    (phaseFirst P20 =
    [(.bus, 2, 6096), (.tables, 139, 33056), (.tape, 146, 34016), (.wire, 867, 167960),
     (.ks, 895, 172592), (.ksLink, 1212, 228032), (.openMain, 1243, 230888)]) ∧
    (100 * streamLanes P20 ≤ 95 * streamCap P20 ∧ 100 * qS P20 ≤ 95 * 16384 ∧
    100 * (tally P20).maxQ ≤ 95 * 2 ^ 20 ∧ 100 * spongeBlocks P20 ≤ 95 * 2 ^ P20.recRowsLog) := by
  rw [tally_maxQ, lengthRule, tally_fsLens]
  decide +kernel

/-- All the `P8` checks below in one kernel check, so that `tally P8` is evaluated once. -/
private theorem checks_P8 : (qS P8 = 1836 ∧ (tally P8).nFS = 1036 ∧ (tally P8).nLeaf = 61 ∧
    (tally P8).nNode = 737 ∧ (tally P8).nPos = 10 ∧ (tally P8).nScalars = 5071 ∧
    piSize P8 = 177288 ∧ hashedLen P8 = 307496 ∧ streamLanes P8 = 38437 ∧
    streamCap P8 = 278528 ∧ (tally P8).maxQ = 12368 ∧ fileSize P8 = 489575 ∧
    (tally P8).sign = 241399 ∧ eOutWords P8 = 61812) ∧
    (lengthRule P8 = true ∧ (tally P8).fsLens =
    [32, 56, 80, 104, 128, 176, 272, 320, 544, 592, 632, 1088, 1160, 1184, 1568, 9104, 12368]) := by
  rw [tally_maxQ, lengthRule, tally_fsLens]
  decide +kernel

/-- `P20` (M′, `S2GM`): `qS` and its classes, the positions queries and the scalars (B1: `qS = 5,464`). -/
theorem qS_P20 : qS P20 = 3895 ∧ (tally P20).nFS = 1337 ∧ (tally P20).nLeaf = 250 ∧
    (tally P20).nNode = 2306 ∧ (tally P20).nPos = 33 ∧ (tally P20).nScalars = 5879 :=
  checks_P20.1

/-- `P20` (M′, `S2GM`): `piSize` and its parts, `L`, `T` lanes of a capacity of 278,528 (KS13: 130,560,
`caps_KS13_P20`), the sponge blocks (B1: `piSize = 464,544` B, two commitments). -/
theorem sizes_P20 : piSize P20 = 332336 ∧ (tally P20).bScalars = 141096 ∧
    (tally P20).bCaps = 16384 ∧ (tally P20).bRows = 95080 ∧ (tally P20).bSibs = 73792 ∧
    hashedLen P20 = 604744 ∧ streamLanes P20 = 75593 ∧ streamCap P20 = 278528 ∧
    spongeBlocks P20 = 4447 :=
  checks_P20.2.1

/-- `P20` (M′, `S2GM`): the signed file, the SIGN body, the `E` output, the largest query, the seed. -/
theorem files_P20 : fileSize P20 = 941871 ∧ (tally P20).sign = 464523 ∧
    eOutWords P20 = 118349 ∧ (tally P20).maxQ = 15224 ∧ seedLen = 6008 :=
  checks_P20.2.2.1

/-- `P20`: the length rule holds, and the distinct FS lengths are sixteen. -/
theorem lengthRule_P20 : lengthRule P20 = true ∧ (tally P20).fsLens =
    [32, 56, 80, 104, 128, 272, 320, 632, 1088, 1160, 1184, 1568, 4176, 8224, 12368, 15224] :=
  checks_P20.2.2.2.1

/-- `P20`: the first entry of each phase (FRZ-0, "Sizes per phase"). -/
theorem phaseFirst_P20 : phaseFirst P20 =
    [(.bus, 2, 6096), (.tables, 139, 33056), (.tape, 146, 34016), (.wire, 867, 167960),
     (.ks, 895, 172592), (.ksLink, 1212, 228032), (.openMain, 1243, 230888)] :=
  checks_P20.2.2.2.2.1

/-- `P8` (M′, `S2GM`): `qS` and its classes, the scalars, `piSize`, `L`, `T`, the largest query, the files (B1:
`qS = 2,189`, `piSize = 214,696`). -/
theorem sizes_P8 : qS P8 = 1836 ∧ (tally P8).nFS = 1036 ∧ (tally P8).nLeaf = 61 ∧
    (tally P8).nNode = 737 ∧ (tally P8).nPos = 10 ∧ (tally P8).nScalars = 5071 ∧
    piSize P8 = 177288 ∧ hashedLen P8 = 307496 ∧ streamLanes P8 = 38437 ∧
    streamCap P8 = 278528 ∧ (tally P8).maxQ = 12368 ∧ fileSize P8 = 489575 ∧
    (tally P8).sign = 241399 ∧ eOutWords P8 = 61812 :=
  checks_P8.1

/-- `P8`: the length rule and seventeen distinct FS lengths. -/
theorem lengthRule_P8 : lengthRule P8 = true ∧ (tally P8).fsLens =
    [32, 56, 80, 104, 128, 176, 272, 320, 544, 592, 632, 1088, 1160, 1184, 1568, 9104, 12368] :=
  checks_P8.2

/-- The capacities of BLUEPRINT §3.3 with WP-0's 5 % margin: `T ≤ 0.95 ·` the stream capacity,
`qS ≤ 0.95 · 16384`, the largest query `≤ 0.95 · 2^20`, sponge blocks `≤ 0.95 · 2^recRowsLog`. -/
theorem caps_P20 : 100 * streamLanes P20 ≤ 95 * streamCap P20 ∧ 100 * qS P20 ≤ 95 * 16384 ∧
    100 * (tally P20).maxQ ≤ 95 * 2 ^ 20 ∧ 100 * spongeBlocks P20 ≤ 95 * 2 ^ P20.recRowsLog :=
  checks_P20.2.2.2.2.2


end Lvm
