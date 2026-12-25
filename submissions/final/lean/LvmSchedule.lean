
section BroadPackedBundle0006
section ScopeLvmParams
/-!
# The lvm parameter record (`P20`, `P8`)

The one parameter record every part of the entry reads: the verifier `V_S`, its schedule
(`LvmSchedule`), the circuit, the extractor and the prover. It is the Lean transcription of
`docs/lvm/ref/params.py` (WP-0, `make`, `P20`, `P8`; BLUEPRINT rev 1.1 §3.1 and §11), field for
field:

* `CH`, the chain table, has `2^logN` rows; Keccak GKR of depth `12` in two segments; 64 slots per
  row (`slotLog = 6`).
* `KS`, the small Keccak table, has `2^ksLog` rows; `BITS` has `2^bitsLog` rows.
* `C_main` has `2^nuMain` words; `C_rec` has `2^nuRec` words, `nuRec = recRowsLog + 5` (32 columns
  of `2^recRowsLog` words, 17 of them the stream).
* WHIR, unique-decoding regime: per queried oracle (`Level`) the fold `ℓ`, the message log `κ`
  after the fold, the rate exponent `R`, the tree height `κ + R`, the cap exponent `c`, the path
  length `height − c`, the query count `t` (`udQueries`) and the leaf row's bytes (level 0: `2^ℓ`
  `K` words of 8 B; later levels `2^ℓ` `E` scalars of 24 B).
* The M3 feedback values `busDepth`, `leafdecReads`, `tableRounds`, `tableEvals` are frozen by
  INT-2 from WP-9's size model of the real M3 instance (`ref/loopir.py` `m3_*`, `params.py`
  `FROZEN`): they shape the bus GKR, the bus phase's one trailing scalar and the table sumcheck.
  The final tables must meet them (`M3.fitsR`, `LvmDecideM3Real`).

Query counts. `t = ⌈sec / −log₂((1 + 2^-R)/2)⌉` in `params.py`, which asserts with exact fractions
that it is the least `t ≥ 1` with `((2^R + 1) / 2^(R+1))^t ≤ 2^-sec`. Here `t` is that least `t`,
found by search on the cleared inequality `(2^R + 1)^t · 2^sec ≤ 2^((R+1) t)` (`udOk`), so no
floating point is involved; `t_P20` below checks the values.
-/

set_option autoImplicit false

namespace Lvm

/-- One queried WHIR oracle (`params.py`, `whir_levels`). -/
structure Level where
  /-- The level's index (0 for the committed word). -/
  level : Nat
  /-- The variables folded at this level, `ℓ`. -/
  fold : Nat
  /-- The message log after the fold, `κ = ν − Σ_{j ≤ i} ℓ_j`. -/
  kappa : Nat
  /-- The rate exponent `R` of the code this level opens (rate `2^-R`). -/
  rate : Nat
  /-- The Merkle tree's height: `κ + R` (the opened code has `2^(κ+R)` positions). -/
  height : Nat
  /-- The cap exponent: the commitment is the `2^cap` nodes of level `cap` of the tree. -/
  cap : Nat
  /-- The siblings on a path from a leaf to the cap: `height − cap`. -/
  path : Nat
  /-- The positions queried (`udQueries`). -/
  t : Nat
  /-- The bytes of one leaf row: `8 · 2^ℓ` at level 0, `24 · 2^ℓ` later. -/
  row : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `((2^R + 1)/2^(R+1))^t ≤ 2^-sec`, cleared of denominators: the per-query escape
`1 − δ = (1 + 2^-R)/2` of the unique-decoding radius `δ = (1 − 2^-R)/2`, to the `t`-th power. -/
def udOk (sec R t : Nat) : Bool := decide ((2 ^ R + 1) ^ t * 2 ^ sec ≤ 2 ^ ((R + 1) * t))

/-- The least `t' ≥ t` with `udOk sec R t'`, searched for at most `fuel` steps. -/
def udSearch : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, t => t
  | fuel + 1, sec, R, t => if udOk sec R t then t else udSearch fuel sec R (t + 1)

/-- **The query count of a level**: the least `t ≥ 1` with `((1 + 2^-R)/2)^t ≤ 2^-sec`
(`params.py`, `ud_queries`). For `R ≥ 1` the escape is at most `3/4`, so `t ≤ 2.41 sec` and the
fuel `4 sec + 1` suffices. -/
def udQueries (sec R : Nat) : Nat := udSearch (4 * sec + 1) sec R 1

/-- The WHIR levels of a word of `2^ν` words (`params.py`, `whir_levels`): from the index `i` and
the message log `k` before the level, per `(ℓ, R, c)`. -/
def mkLevels (sec : Nat) : Nat → Nat → List (Nat × Nat × Nat) → List Level
  | _, _, [] => []
  | i, k, (l, R, c) :: rest =>
    let k' := k - l
    let h := k' + R
    { level := i, fold := l, kappa := k', rate := R, height := h, cap := c, path := h - c,
      t := udQueries sec R, row := if i = 0 then 8 * 2 ^ l else 24 * 2 ^ l } ::
      mkLevels sec (i + 1) k' rest

/-! ## Constants of the protocol (`params.py`, `make`; leanVM) -/

/-- Keccak GKR depth: rounds per segment (leanVM `KECCAK_DEPTH`). -/
def gkrDepth : Nat := 12
/-- Keccak GKR segments: `24 / gkrDepth`. -/
def gkrSegments : Nat := 2
/-- `⌈log₂ gkrSegments⌉` (leanVM `KECCAK_SEGMENT_BITS`). -/
def segmentBits : Nat := 1
/-- The tape's Keccak GKR depth (lvm2 BLUEPRINT2 §1.2 T2, S2: `Shape { logN, 24 }`, one segment, no
segment bits). -/
def tapeDepth : Nat := 24
/-- Lanes of the digest column `D` (lanes 0–3 of each tape row's output; BLUEPRINT2 §1.1). -/
def dLanes : Nat := 4
/-- Slots per `CH` row, as a log: 64 (leanVM `q_keccak` slot bits). -/
def slotLog : Nat := 6
/-- `CH` slots used: `in` 25, `mid` 25, `Y` 4. -/
def chSlotsUsed : Nat := 54
/-- `C_rec` stream columns: `M_l[i] = Σ[17 i + l]`. -/
def recStreamCols : Nat := 17
/-- `C_rec` columns. -/
def recCols : Nat := 32
/-- Positions drawn from one positions answer (8 bit fields of at most 24 bits). -/
def positionsPerAnswer : Nat := 8
/-- The bus's tuple width as a log (leanVM `BUS_BITS`). -/
def busBits : Nat := 4
/-- Ring-switching stages (leanVM `RING_MAP_SHIFTS`, six challenges). -/
def ringStages : Nat := 6
/-- Bits of a `K` word. -/
def kBits : Nat := 64
/-- Lanes of a Keccak state. -/
def lanes : Nat := 25
/-- `⌈log₂ 25⌉`: the lane point's length. -/
def laneBits : Nat := 5
/-- Instances per GKR pack, as a log (sixteen). -/
def packBits : Nat := 4
/-- Coefficients of the RMFE product polynomial (leanVM `PRODUCT_BITS = 47`). -/
def productBits : Nat := 47
/-- Bit-position variables of a Keccak layer's local sumcheck (`1600 ≤ 2^11`). -/
def localBits : Nat := 11
/-- Bytes of an `E` scalar: three little-endian lanes. -/
def eBytes : Nat := 24
/-- Bytes of a Merkle node (a digest). -/
def nodeBytes : Nat := 32
/-- Bytes of a signature in a proof: `idx u64 ‖ 133 × 32 ‖ 16 × 32`. -/
def sigBytes : Nat := 8 + 133 * 32 + 16 * 32
/-- **The accumulator's variables `D`** (BLUEPRINT §12.2, A23): `Φ` is a multilinear in `D`
variables, the table point's `tableRounds` then the column index's `accLog`
(`Params.accLog = accVars − tableRounds`: 11 at `P20`, 12 at `P8`). The header carries
`acc_in = (pt ∈ E^D, y)`. Re-frozen with the final program (`fitsR` checks `nFix ≤ 2^accLog`). lvm2 roll 8 (B1,
the typed backend): `D = 43`, `Φ_Q`'s variables `2 + 20 + 21` (`LvmTypedVInst.phiVarsN_eq`); the header's `acc_in`
carries 43 coordinates (B1-V's `dAccT` reads them as `acc_in.pt`). -/
def accVars : Nat := 43
/-- Bytes of the `S` proof header: `'S' pad[7] | b u64 | vk | c_L | s | n u64 | h | σ_leaf |
acc_in` (`acc_in`: `accVars + 1` `E` scalars, `pt` then `y`; A23). -/
def headerBytes : Nat := 8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes + eBytes * (accVars + 1)
/-- The header offset of `acc_in` (4,928: right after `σ_leaf`). -/
def offAcc : Nat := 8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes


/-- The first query of `V_S`: the seven bytes `"lvm/1\0\0"`. -/
def q0Bytes : List UInt8 := [0x6c, 0x76, 0x6d, 0x2f, 0x31, 0x00, 0x00]

/-! ## The record -/

/-- **The parameter record** (`params.py`, `Params`). -/
structure Params where
  /-- The set's name. -/
  name : String
  /-- `CH` has `2^logN` rows. -/
  logN : Nat
  /-- `KS` has `2^ksLog` rows. -/
  ksLog : Nat
  /-- `BITS` has `2^bitsLog` rows. -/
  bitsLog : Nat
  /-- `C_main` has `2^nuMain` words. -/
  nuMain : Nat
  /-- `C_rec` has 32 columns of `2^recRowsLog` words. -/
  recRowsLog : Nat
  /-- Per-group position escape `2^-secBits`. -/
  secBits : Nat
  /-- `C_main`'s WHIR levels. -/
  mainLevels : List Level
  /-- `C_rec`'s WHIR levels (one). -/
  recLevels : List Level
  /-- The bus grand-product GKR depth (`⌈log₂⌉` of the push leaves; INT-2 freeze). -/
  busDepth : Nat
  /-- Scalars after the bus GKR (WP-9: one, which must be zero). -/
  leafdecReads : Nat
  /-- Rounds of the table sumcheck (the tallest sumcheck table's log-height). -/
  tableRounds : Nat
  /-- Column evaluations sent after the table sumcheck (every column, fixed ones too). -/
  tableEvals : Nat
  /-- The index of the header array `PUB` among the sumcheck tables (A23: its value column is the
  one fixed column outside `Φ`; `pubCheck` evaluates it from the header lanes). -/
  pubTab : Nat
  /-- The proof-of-work bits on every WHIR level's query group (PI-GRIND; `UdConfig.grind`): `0`
  is no grinding (v1's levels and reading); with `g > 0` each level's `t` is `udQueries (sec − g) R`
  and the level reads a separating challenge, a nonce and a PoW challenge before its positions. -/
  grind : Nat
  /-- `C_main`'s WHIR levels take an out-of-domain sample on every level with a next commitment
  (lvm2 JB-VQP, J1: `C_main` at the Johnson radius, `whirLevelsJ`); `C_rec` stays in unique
  decoding. -/
  mainOod : Bool := false
  /-- `C_rec`'s WHIR levels take an out-of-domain sample on every level with a next commitment (lvm2
  J2P-VQP, J2′: `C_rec` at the Johnson radius, `cfgRec20Jp`; JB-L §3's transcript). -/
  recOod : Bool := false
  /-- The transcript stage (lvm2 E2-FT, E2F-QH3, route A): `0` = `S2GM` (roll 11; every `E` scalar 24 B), `1` =
  `S2GF` (the `E2` front with ground challenges, the root OOD pin, the coordinate-split typed phase:
  `LvmSchedule.phasesS2GF`), `2` = `S2GT` (the typed phases at `E2`), `3` = `S2GU` (lvm2 U-TAPE: `KS` merged into
  the tape, `LvmSchedule.phasesS2GU`). `P20`/`P8` are stage `0`. -/
  stage : Nat := 0
  /-- A23's variables `D` in the header's `acc_in` (`accV + 1` `E` scalars): `accVars = 43` at stage `0`, `44` at
  `S2GF` (amendment 1: three selector bits). -/
  accV : Nat := accVars
  /-- lvm2 MB-LIN (stage `S2GL`, Lean stage `3` with `mbLin`): the mini-bus has no table phase; its three final GKR
  claims become three `K`-linear claims on `C_main` (`LvmSchedule.phasesS2GL`). `false` everywhere else. -/
  mbLin : Bool := false
  /-- lvm2 σ_LEAF (stage `S2GS`, Lean stage `3` with `mbLin` and `leafOut`): the `S` header carries no `σ_leaf` (its
  597 words sit in the node's decoded window; the node circuit checks them). `false` everywhere else. -/
  leafOut : Bool := false
  deriving Repr, Inhabited

namespace Params

/-- `C_rec` has `2^nuRec` words. -/
def nuRec (p : Params) : Nat := p.recRowsLog + 5

/-- `C_main`'s final message log: the last level's `κ`. -/
def mainFinalLog (p : Params) : Nat := (p.mainLevels.getLastD default).kappa

/-- `C_rec`'s final message log. -/
def recFinalLog (p : Params) : Nat := (p.recLevels.getLastD default).kappa

/-- The accumulator's column-index variables `dk = D − tableRounds` (the batching challenges `κ`;
A23). -/
def accLog (p : Params) : Nat := accVars - p.tableRounds

end Params

/-- The header's fixed part (the 615 lanes before `acc_in`: WP-0's 4,928 bytes). -/
def hdrFix : Nat := 8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes

/-- The header's fixed part without `σ_leaf` (lvm2 σ_LEAF, `p.leafOut`: `'S' pad[7] | b | vk | c_L | s | n | h`, 152 B,
the 18 lanes after the first before `acc_in`). -/
def hdrFixS : Nat := 8 + 8 + 32 + 32 + 32 + 8 + 32

/-- **The header's bytes at `p`** (`acc_in` carries `p.accV + 1` scalars, `p.accV ≥ accVars`): `headerBytes` and
`eBytes` per variable past `accVars` (`= headerBytes` at `P20`/`P8`, `+ 24` at `S2GF`); from stage `2` on (lvm2
S2GT, GT-L, lead decision D2; S2GU, U-TAPE, the same header) the fixed part and `acc_in`'s scalars of 16 B (5,664 at
`P20T` and `P20U`); with `p.leafOut` (lvm2 σ_LEAF, `S2GS`) the fixed part without `σ_leaf`, `hdrFixS` (888 at `P20S`). -/
def headerBytesP (p : Params) : Nat :=
  if 2 ≤ p.stage then (if p.leafOut then hdrFixS else hdrFix) + 16 * (p.accV + 1)
  else headerBytes + eBytes * (p.accV - accVars)

/-- The seed's length at `p`: the salt `a₀` and the header from byte 8. -/
def seedLenP (p : Params) : Nat := 32 + headerBytesP p - 8

/-- The header below stage `2`: `headerBytes` and `eBytes` per variable past `accVars`. -/
theorem headerBytesP_ne2 {p : Params} (hS : p.stage < 2) : headerBytesP p = headerBytes + eBytes * (p.accV - accVars) :=
  ite_eq_right (Nat.not_le.mpr hS)

/-- Every stage's header holds its σ_leaf-free fixed part. -/
theorem hdrFixS_le_P (p : Params) : hdrFixS ≤ headerBytesP p := by
  unfold headerBytesP
  split
  · split
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
  · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)

/-- Every stage whose header carries `σ_leaf` (`p.leafOut = false`: every stage before `S2GS`) holds its fixed part. -/
theorem hdrFix_le_P (p : Params) (hl : p.leafOut = false := by rfl) : hdrFix ≤ headerBytesP p := by
  unfold headerBytesP
  rw [hl, if_neg Bool.false_ne_true]
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)

/-- Every stage's header holds its first 8 bytes. -/
theorem eight_le_hdrP (p : Params) : 8 ≤ headerBytesP p := Nat.le_trans (by decide) (hdrFixS_le_P p)

/-- The seed's length is the salt and the header from byte 8. -/
theorem seedLenP_eq (p : Params) : seedLenP p = 32 + (headerBytesP p - 8) := by
  have := eight_le_hdrP p
  unfold seedLenP; omega

/-- The levels with their query counts replaced by `ts` (none replaced when `ts = []`): the Johnson
regime's counts (JB-DES §1.2) are not `udQueries`. -/
def withT (ls : List Level) (ts : List Nat) : List Level :=
  if ts = [] then ls else List.zipWith (fun L t => { L with t := t }) ls ts

/-- The levels with level 0's leaf narrowed to the stack's `occ` occupied lanes (`0`: all of them):
the stack's last lanes hold no data, so a leaf leaves them out and the verifier reads them as zero
(`Lvm.FS.Scheme.occ`). -/
def withRow0 (ls : List Level) (occ : Nat) : List Level :=
  match ls with
  | L :: rest => (if occ = 0 then L else { L with row := 8 * occ }) :: rest
  | [] => []

/-- A parameter set from its free choices (`params.py`, `make`). With `grind = g > 0` (PI-GRIND)
every level's query count is `udQueries (secBits − g) R`: the PoW challenge's `g` zero bits take
`2^-g` off each group's escape. `mainOcc`, `recOcc` (`0`: all 64) are the occupied lanes of the
commitments' roots, whose leaves carry only those words (`withRow0`). -/
def mkParams (name : String) (logN secBits recRowsLog nuMain : Nat)
    (mainFolds mainRates mainCaps recFolds recRates recCaps : List Nat) (ksLog bitsLog : Nat)
    (busDepth leafdecReads tableRounds tableEvals pubTab : Nat) (grind : Nat := 0)
    (mainT : List Nat := []) (mainOod : Bool := false) (recT : List Nat := []) (recOod : Bool := false)
    (mainOcc recOcc : Nat := 0) : Params where
  name := name
  logN := logN
  ksLog := ksLog
  bitsLog := bitsLog
  nuMain := nuMain
  recRowsLog := recRowsLog
  secBits := secBits
  mainLevels :=
    withRow0 (withT (mkLevels (secBits - grind) 0 nuMain (mainFolds.zip (mainRates.zip mainCaps))) mainT) mainOcc
  recLevels :=
    withRow0 (withT (mkLevels (secBits - grind) 0 (recRowsLog + 5) (recFolds.zip (recRates.zip recCaps))) recT) recOcc
  busDepth := busDepth
  leafdecReads := leafdecReads
  tableRounds := tableRounds
  tableEvals := tableEvals
  pubTab := pubTab
  grind := grind
  mainOod := mainOod
  recOod := recOod

/-- **The production set** (lvm2 roll 8, B1: the typed bus-free backend; B1-G0, B1-P3P4): `C_main` at the Johnson
radius, `cfgMain23Jq`'s counts `115, 77, 58` with OOD samples, physical `ν = 23` (`D` 4, `T` 1, `KS13` in the
fifth `2^20` slot, rate 1/4 at level 0: `(ℓ, R, c) = (6,2,8) (4,3,7) (4,4,7)`, final `2^9`); `C_rec` as J2′
(`cfgRec20Jp`, `g = 14`). The four feedback values are the mini-bus's (`LvmQTypedMB.mbT`, `fitsMiniB`). Z2: one
leaf length serves both shapes (stride 1, and stride 2 for `n ≤ 2^18`, logical `ν = 22` on the even words): the
big step's `KS` block ends in lane 45, so `C_main`'s root leaves carry 46 words (368 B, 3 permutations); `C_rec`'s
stream and `σ'` fill its lanes 0–34 (35 words, 280 B). -/
def P20 : Params :=
  -- lvm2 roll 8 (B1-IX, refreeze2 `S2GB1`): the typed backend at physical ν = 23 (B1-G0, B1-P3P4): `C_main`
  -- `(6,2,115) (4,3,77) (4,4,58)` (`cfgMain23Jq`, rate 1/4 at level 0, final 2^9), `KS13`; the four feedback
  -- values are the mini-bus's (R11-E S2GM: `busDepth 12`, one leaf scalar, `tableRounds 6`, `tableEvals 633`: `qasm genb`'s
  -- record of `mbT`, `fitsMiniB`); `pubTab` is unused (no `PUB` table); `C_main`'s root leaves carry 46 words
  -- (the `KS` block above the typed region `T` ends in lane 45 of 64 lanes of 2^17 words: `qasm genb`'s OCC)
  -- lvm2 roll 11 (R11-E, `S2GM`, M′): no `C_rec` commitment (`recLevels = []`): the stream, `σ'` and the `X` rows
  -- are `C_main`'s stream block `S` (`2^(recRowsLog + 5)` words, `nuRec`); its 17 columns at stride `2^14` reach lane
  -- 46, so `C_main`'s root leaves carry 47 words (376 B; a leaf query is 4 permutations, `leafPerms 47`)
  mkParams "P20" 20 129 14 23 [6, 4, 4] [2, 3, 4] [8, 7, 7] [] [] [] 13 13
    12 1 6 633 0 14 [115, 77, 58] true [] false (mainOcc := 47) (recOcc := 0)

/-- **The test set** (lvm2 JB-VQP, J1 at P8: Johnson counts `33, 17, 11` at 20-bit security, `g = 4`,
smallest `η` with `ηn ≥ 1`; JB-DES's model) (lvm2 FRZ-0, `S2P8`): the tape has `2^9` rows (leanVM's minimum Keccak batch),
20-bit query security, `C_main` `2^23` with three levels (caps `2^4`, final `2^9`), and, since the
depth-24 tape overflows v1's stream, `C_rec` 32 × 2^13 (`ν = 18`, final `2^12`) and `KS` `2^14`
(FRZ-0 "P8 deviation"). The feedback values are FRZ-1's (stage S4 with EV-DIET (R5): `21, 1, 16, 2522`, `PUB` 108).
`C_main`'s root leaves carry 39 words (312 B), the lanes its tables occupy; `C_rec`'s carry 35 (280 B). -/
def P8 : Params :=
  -- lvm2 roll 8 (B1-IX, `S2GB1`): the typed backend; `C_main` as J2′; `C_rec` 32 × 2^14 (`P20`'s: the typed
  -- relayout's 19 rounds), so `KS14` at `P8`; `T` and `KS` above `2^22` (`TNat.okB`), root leaves of 51 words;
  -- the mini-bus record `11, 1, 5, 378` (R11-E S2GM)
  -- lvm2 roll 11 (R11-E, `S2GM`): no `C_rec`; the stream block `S` above `KS` (lanes 48–51)
  mkParams "P8" 9 20 14 23 [6, 4, 4] [1, 2, 3] [4, 4, 4] [] [] [] 14 12
    11 1 5 378 0 4 [33, 17, 11] true [] false (mainOcc := 52) (recOcc := 0)

/-! ## Test sets with grinding (PI-GRIND; not frozen)

`P20`'s and `P8`'s free choices with `g` PoW bits per WHIR query group (`grind`): the query counts
drop to `udQueries (sec − g) R`, each level reads one more scalar (the nonce) and draws two more
challenges (the separator, the PoW challenge). Not a frozen record: FRZ-1 re-freezes `P20` with
`g = 14` (and the stream, layout and LoopIR feedback values with it). -/

/-- `P20` with `g = 14`: `C_main` `t = 170, 139, 127` (B1: rates `2, 3, 4`), `C_rec` `t = 170, 139` (PI-GRIND §3);
`P20`'s occupied lanes. -/
def P20G : Params :=
  mkParams "P20G" 20 129 14 23 [6, 4, 4] [2, 3, 4] [8, 7, 7] [] [] [] 13 13
    12 1 6 633 0 14 (mainOcc := 47) (recOcc := 0)

/-- `P8` with `g = 4`: the test set of the end-to-end grinding test. -/
def P8G : Params :=
  mkParams "P8G" 9 20 14 23 [6, 4, 4] [1, 2, 3] [4, 4, 4] [] [] [] 14 12
    11 1 5 378 0 4 (mainOcc := 52) (recOcc := 0)

/-! ## Checks against WP-0 (`ref/sizes.md`, Parameters table) -/

/-- The header is 5,984 B: WP-0's 4,928 (`sizes.md`; BLUEPRINT said 4,936) and `acc_in`'s 1,056 (A23 at `Φ_Q`'s
43 variables, B1). -/
theorem headerBytes_eq : headerBytes = 5984 := by decide

/-- A23's accumulator: `D = 43` (`Φ_Q`'s variables, B1), `acc_in` at byte 4,928; no `PUB` table (`pubTab` unused,
`0`); `accLog` (the bus path's `κ`) is not read by the typed schedule. -/
theorem acc_P20_P8 : accVars = 43 ∧ offAcc = 4928 ∧ P20.pubTab = 0 ∧ P8.pubTab = 0 := by decide

/-- The query counts of `P20`: 230, 115, 77 (`C_main`) and 115, 77 (`C_rec`, J2′: `cfgRec20Jp`). -/
theorem t_P20 : P20.mainLevels.map Level.t = [115, 77, 58] ∧
    P20.recLevels = [] ∧ P20.recOod = false := by decide +kernel

/-- The query counts of `P8`: 33, 17, 11 and 17, 11 (J2′: `cfgRec18Jp`). -/
theorem t_P8 : P8.mainLevels.map Level.t = [33, 17, 11] ∧
    P8.recLevels = [] ∧ P8.recOod = false := by decide +kernel

/-- A level's geometry `[ℓ, κ, R, height, cap, path, row]`, the columns of `sizes.md`. -/
def Level.shape (L : Level) : List Nat := [L.fold, L.kappa, L.rate, L.height, L.cap, L.path, L.row]

/-- `P20`'s levels: `[ℓ, κ, R, height, cap, path, row]` as in lvm2 `ref/sizes.md` (FRZ-0). -/
theorem levels_P20 :
    P20.mainLevels.map Level.shape =
      [[6, 17, 2, 19, 8, 11, 376], [4, 13, 3, 16, 7, 9, 384], [4, 9, 4, 13, 7, 6, 384]] ∧
    P20.recLevels = [] ∧ P20.mainFinalLog = 9 ∧ P20.nuRec = 19 := by decide +kernel

/-- `P8`'s levels, as in lvm2 `ref/sizes.md` (FRZ-0). -/
theorem levels_P8 :
    P8.mainLevels.map Level.shape =
      [[6, 17, 1, 18, 4, 14, 416], [4, 13, 2, 15, 4, 11, 384], [4, 9, 3, 12, 4, 8, 384]] ∧
    P8.recLevels = [] ∧ P8.mainFinalLog = 9 ∧ P8.nuRec = 19 := by decide +kernel

/-- The test sets are the frozen sets but for `t` and `grind` (so they cannot drift apart silently). -/
theorem shapes_G : P20G.mainLevels.map Level.shape = P20.mainLevels.map Level.shape ∧
    P20G.recLevels.map Level.shape = P20.recLevels.map Level.shape ∧
    P8G.mainLevels.map Level.shape = P8.mainLevels.map Level.shape ∧
    P8G.recLevels.map Level.shape = P8.recLevels.map Level.shape ∧
    [P20G.logN, P20G.ksLog, P20G.bitsLog, P20G.nuMain, P20G.recRowsLog, P20G.secBits, P20G.busDepth,
      P20G.leafdecReads, P20G.tableRounds, P20G.tableEvals, P20G.pubTab] =
    [P20.logN, P20.ksLog, P20.bitsLog, P20.nuMain, P20.recRowsLog, P20.secBits, P20.busDepth,
      P20.leafdecReads, P20.tableRounds, P20.tableEvals, P20.pubTab] ∧
    [P8G.logN, P8G.ksLog, P8G.bitsLog, P8G.nuMain, P8G.recRowsLog, P8G.secBits, P8G.busDepth,
      P8G.leafdecReads, P8G.tableRounds, P8G.tableEvals, P8G.pubTab] =
    [P8.logN, P8.ksLog, P8.bitsLog, P8.nuMain, P8.recRowsLog, P8.secBits, P8.busDepth,
      P8.leafdecReads, P8.tableRounds, P8.tableEvals, P8.pubTab] := by
  decide +kernel

/-- The frozen sets grind (lvm2 S2G: PI-GRIND's `g = 14` at `P20`, `g = 4` at `P8`; `refreeze2.py --stage S2G`),
and equal the test sets but for the name. -/
theorem grind_P20_P8 : P20.grind = 14 ∧ P8.grind = 4 := ⟨rfl, rfl⟩

/-- The query counts of `P20G` (`udQueries 115 R`) and `P8G` (`udQueries 16 R`). -/
theorem t_P20G_P8G : P20G.mainLevels.map Level.t = [170, 139, 127] ∧
    P20G.recLevels = [] ∧ P20G.grind = 14 ∧
    P8G.mainLevels.map Level.t = [39, 24, 20] ∧ P8G.recLevels = [] ∧ P8G.grind = 4 := by
  decide +kernel

/-- Every positions answer carries 8 positions: `8 · height ≤ 192` on every level of both sets. -/
theorem positions_fit :
    (P20.mainLevels ++ P20.recLevels ++ P8.mainLevels ++ P8.recLevels ++ P20G.mainLevels ++
      P20G.recLevels ++ P8G.mainLevels ++ P8G.recLevels).all
      (fun L => decide (positionsPerAnswer * L.height ≤ 192)) = true := by decide +kernel

end Lvm

end ScopeLvmParams

section ScopeLvmFieldK
-- Ported from `rf-k` `submissions/flock-recursive/lean/FRFieldBase.lean` (branch kk/base at 8bff272b),
-- renamed `FR.B64` → `Lvm.FK`; `beta`, `mulBeta` (FR's GF(2^128) constant) dropped. FR's file is a copy of
-- spartan-srom's `SpartanSromFieldBase.lean` with the 64 × 64 product factored out as `clmul64`.

/-!
# `GF(2^64)` on machine words

`FK` is `GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` stored in one `UInt64`, bit `i` the coefficient of
`x^i`: the polynomial basis and bit order of CompPoly's `BF64` (`CompPoly.Fields.Binary.BF64`,
CompPoly `572f997`). `BF64` stores a `BitVec 64`, whose compiled code is `Nat` arithmetic; `FK`
stores the same bits in a `UInt64`, so its compiled code is word arithmetic.

* Addition is `xor`.
* Multiplication is a carry-less product giving 128 bits in two words, followed by a fold of the
  high word by `x^64 = x^4 + x^3 + x + 1` (`reduce`). The product is Karatsuba over the 32-bit
  halves: three products of words below `2^32` (`clmul32`), each sixteen integer products of the
  operands split into the four classes of bit positions modulo 4, whose column sums (at most 8)
  never carry into the next position of the same class. v3's 64-step shift-and-add loop
  (`mulLoop`) is kept as the reference; the product is equal to it (`mul_eq_mulLoop`).
* Squaring spreads the bits of the input (bit `i` to bit `2 i`, by five mask-and-shift steps) and
  reduces.
* Inversion is CompPoly's Itoh-Tsujii addition chain, with `0⁻¹ = 0`.
* Bytes are the eight little-endian bytes of the word, CompPoly's `ByteCodec BF64`.

The agreement with `BF64` is in `LvmFieldKCorrect`.
-/

namespace Lvm

/-- An element of `GF(2^64)`: bit `i` of `val` is the coefficient of `x^i`. -/
structure FK where
  /-- The polynomial-basis word. -/
  val : UInt64
  deriving DecidableEq, Inhabited, Hashable

namespace FK

instance : BEq FK := ⟨fun a b => a.val == b.val⟩

/-- `==` is equality (review S-A-m1). -/
instance : LawfulBEq FK where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg FK.mk (eq_of_beq (α := UInt64) h)
  rfl {a} := beq_self_eq_true (α := UInt64) a.val

instance : Repr FK := ⟨fun a _ => repr a.val⟩

/-- Zero. -/
instance : Zero FK := ⟨⟨0⟩⟩
/-- One: the constant polynomial. -/
instance : One FK := ⟨⟨1⟩⟩

/-- Addition, subtraction and negation are coefficientwise `xor` in characteristic two. -/
@[inline] def add (a b : FK) : FK := ⟨a.val ^^^ b.val⟩

instance : Add FK := ⟨add⟩
instance : Sub FK := ⟨add⟩
instance : Neg FK := ⟨fun a => a⟩

/-! ## Multiplication -/

/-- The state of the shift-and-add product: the multiplier bits `a` still to read, the
multiplicand times the current power of `x` as the 128-bit `(bl, bh)`, and the 128-bit
accumulator `(lo, hi)`. -/
structure MulState where
  /-- The multiplier, shifted so that its bit `0` is the next bit to read. -/
  a : UInt64
  /-- The low word of the shifted multiplicand. -/
  bl : UInt64
  /-- The high word of the shifted multiplicand. -/
  bh : UInt64
  /-- The low word of the accumulator. -/
  lo : UInt64
  /-- The high word of the accumulator. -/
  hi : UInt64

/-- One bit of the product: add the multiplicand to the accumulator if bit `0` of `a` is set
(branch-free, by the mask `0 - (a &&& 1)`), then shift `a` right and the multiplicand left. -/
@[inline] def mulStep (s : MulState) : MulState :=
  let m := (0 : UInt64) - (s.a &&& 1)
  ⟨s.a >>> 1, s.bl <<< 1, (s.bh <<< 1) ^^^ (s.bl >>> 63), s.lo ^^^ (s.bl &&& m),
    s.hi ^^^ (s.bh &&& m)⟩

/-- Reduce the 128-bit value `hi * x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`.

`hi * x^64 = hi * (x^4 + x^3 + x + 1)`, whose bits above 63 are the word
`c = (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)`, below `2^4`; folding `c` once more stays below
`2^8`. Both folds are one multiplication of `d = hi ^^^ c` by `x^4 + x^3 + x + 1`, truncated. -/
@[inline] def reduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)

/-- The carry-less product loop, four bits per round (`n` rounds), ending in `reduce` (v3's
multiplication, `16` rounds; kept as the reference of `mul`). The state is passed as five words,
so the compiled loop allocates nothing. -/
def mulLoop : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, lo, hi => reduce lo hi
  | n + 1, a, bl, bh, lo, hi =>
    let s := mulStep (mulStep (mulStep (mulStep ⟨a, bl, bh, lo, hi⟩)))
    mulLoop n s.a s.bl s.bh s.lo s.hi

/-- The carry-less product of two words below `2^32` (a word below `2^63`): the operands split
into the bits at positions `≡ r (mod 4)`, `r < 4`; the integer product of the class-`r` part of
`x` and the class-`s` part of `y` has, at the positions of class `r + s`, the carry-less product's
bits (each column adds at most eight bits, so its sum fits in the four positions up to the next
one of its class). -/
@[inline] def clmul32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x11111111
  let x1 := x &&& 0x22222222
  let x2 := x &&& 0x44444444
  let x3 := x &&& 0x88888888
  let y0 := y &&& 0x11111111
  let y1 := y &&& 0x22222222
  let y2 := y &&& 0x44444444
  let y3 := y &&& 0x88888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)

/-- A 128-bit value as two words, `lo + x^64 hi`. -/
structure U128 where
  /-- The low word. -/
  lo : UInt64
  /-- The high word. -/
  hi : UInt64

/-- The carry-less product of two words, `lo + x^64 hi`: Karatsuba over their 32-bit halves
(three `clmul32`), unreduced. -/
@[inline] def clmul64 (a b : UInt64) : U128 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p0 := clmul32 a0 b0
  let p2 := clmul32 a1 b1
  let pm := clmul32 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ p0 ^^^ p2
  ⟨p0 ^^^ (pm <<< 32), p2 ^^^ (pm >>> 32)⟩

/-- Multiplication: the carry-less product of the words (`clmul64`), reduced. -/
def mul (a b : FK) : FK :=
  let p := clmul64 a.val b.val
  ⟨reduce p.lo p.hi⟩

instance : Mul FK := ⟨mul⟩

/-- Spread the low 32 bits of `x`: bit `i` goes to bit `2 i`, the other bits are `0`. -/
@[inline] def spread (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555

/-- Squaring: in characteristic two the carry-less square spreads the bits, so the low word
spreads the low half of `a` and the high word the high half. -/
@[inline] def sq (a : FK) : FK := ⟨reduce (spread a.val) (spread (a.val >>> 32))⟩

/-- The Frobenius power `a ^ (2 ^ k)`, by `k` squarings. -/
def frob : Nat → FK → FK
  | 0, a => a
  | k + 1, a => frob k (sq a)

/-- The multiplicative inverse by CompPoly's Itoh-Tsujii chain (`BF64.invItohTsujii`):
`a⁻¹ = (a ^ (2 ^ 63 - 1)) ^ 2`, with `a ^ (2 ^ k - 1)` along `1, 2, 3, 6, 7, 14, 15, 30, 31, 62,
63`, and `0⁻¹ = 0`. -/
def inv (a : FK) : FK :=
  if a.val = 0 then 0 else
    let u1 := a
    let u2 := frob 1 u1 * u1
    let u3 := frob 1 u2 * u1
    let u6 := frob 3 u3 * u3
    let u7 := frob 1 u6 * u1
    let u14 := frob 7 u7 * u7
    let u15 := frob 1 u14 * u1
    let u30 := frob 15 u15 * u15
    let u31 := frob 1 u30 * u1
    let u62 := frob 31 u31 * u31
    let u63 := frob 1 u62 * u1
    sq u63

instance : Inv FK := ⟨inv⟩

/-- Square-and-multiply: `powGo k b e acc = acc * b ^ e` whenever `e ≤ k`. The fuel `k` makes the
recursion structural on a natural number, so the kernel evaluates powers by peeling literals
(Mathlib's `npowBinRec` recurses through `Nat.binaryRec`, which the kernel unfolds slowly). -/
def powGo : Nat → FK → Nat → FK → FK
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- Powers by repeated squaring. -/
instance : Pow FK Nat := ⟨fun a n => powGo n a n 1⟩

/-- The element with the given polynomial-basis word. -/
@[inline] def ofUInt64 (w : UInt64) : FK := ⟨w⟩

/-- The polynomial-basis word of an element. -/
@[inline] def toUInt64 (a : FK) : UInt64 := a.val

/-- The generator `x` of `FK` over `GF(2)`, the class of `x` modulo the modulus. -/
def x : FK := ⟨2⟩

/-! ## Bytes -/

/-- The eight little-endian bytes of the word, CompPoly's `ByteCodec BF64` encoding. -/
def toBytes (a : FK) : Vector UInt8 8 :=
  #v[a.val.toUInt8, (a.val >>> 8).toUInt8, (a.val >>> 16).toUInt8, (a.val >>> 24).toUInt8,
    (a.val >>> 32).toUInt8, (a.val >>> 40).toUInt8, (a.val >>> 48).toUInt8,
    (a.val >>> 56).toUInt8]

/-- The element with the given eight little-endian bytes; every byte string decodes. The shifted
bytes do not overlap, so `+` is `|||` here. -/
def ofBytes (v : Vector UInt8 8) : FK :=
  ⟨v[0].toUInt64 + (v[1].toUInt64 <<< 8) + (v[2].toUInt64 <<< 16) + (v[3].toUInt64 <<< 24) +
    (v[4].toUInt64 <<< 32) + (v[5].toUInt64 <<< 40) + (v[6].toUInt64 <<< 48) +
    (v[7].toUInt64 <<< 56)⟩

end FK

end Lvm

end ScopeLvmFieldK
end BroadPackedBundle0006

section BroadLvmSchedule
-- (DIET: `checks_G` and `caps_KS13_P20`, used nowhere, moved verbatim to `lean-s1-parked/LvmScheduleOff.lean`.)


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
end BroadLvmSchedule
