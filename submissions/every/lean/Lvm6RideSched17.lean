-- New for M-c1 (C6/C7 package 1): the step schedule with sumcheck riders on the tree batch's plain cubic rounds,
-- stage 1 (typed zerocheck and wiring) and stage 2 (also the sponge core and link), as data, with the counts.
import Lvm6FormatP17
import SmallCapsDense

/-!
# Riders on the tree's cubic rounds: schedule and counts (`P17`, ALLCS compact format)

**Representation.** A schedule is a list of `Ent`: an `Item` of `Lvm6.V` (`.i x`), or an `E` item whose values
carry their compact-front kind (`.e ks`: `0` stored, `2` a repeat of a stored word, `3` derived by the verifier;
`SmallCapsDense.frontSegs`' kinds). `itemsOf S` is the schedule in `Lvm6.V`'s representation; every count of
`Lvm6VSched` (`bytesOf`, `queriesOf`, `noncesOf`, `fsLenOK`, `qOf`) applies to it.

`cur` is ALLCS's schedule: `cur_items` (it is `V.sched17` with `P17`'s sponge and typed parts) and `cur_front`
(its front kinds are exactly `SmallCaps.frontSegs`) pin the model to the deployed format.

**Riders.** A `Stretch ⟨r, L, h₀, n, k₀⟩` says: rider rounds `k₀ … k₀+n−1` of sub-chain `r` ride the cubic
position rounds `h₀ … h₀+n−1` of tree layer `L` (`0 … 23`; each layer has 11, of which layer 0's last three
are vacuous and cannot host). The protocol per host layer (`hostLayer`):
* before host round `h`: one fresh join scalar `G 1` (`μ`) for every stretch that starts there (a rider's first
  round, or its return after a host-layer close);
* host round `h`: the message is today's three values of the cubic `s_host + Σ μ_r · s_r`, where `s_r` is the
  rider's round polynomial in plain form (an equality-mode round `eq(p_i, x)·g(x)`); the challenge `G 2` is the
  host's and binds every rider's variable;
* after host round `h`: the end values of every sub-chain whose last round it was (`Rider.ends`); the verifier
  splits `host = combined − μ_r · (rider end value from those values)`;
* the close `t₀ t₁ t₂`, `β`: with no rider in flight `t₀` is derived as today; with `m ≥ 1` riders in flight,
  `t₀` and `m − 1` rider claims are sent, the last rider claim is `(combined − host(t))/μ` (`closeOf`);
  in-flight riders are held (not combined) through the next layer's head and 14 equality rounds and come back
  with a fresh join scalar.
Riders never ride equality-mode host rounds, so no host round's degree or value count changes (`degOK`).

**Layer kinds.** The host-layer definitions take the layers' kinds `kd : Nat → LKind` (`hostLayerK`, `treeEK`,
`roundKindsK`, `closeOfK`, `hostTableK`, `usableK`, `boundsOKK`): `K` is the layer above, `H` the H(0) position
stage (six cubic `z` rounds, three quadratic slot rounds whose message has `hostDegK` values, the pivot `m₀ m₁` and
the held rider claims, `β`). Today's names are the instance `kdK` (`…_inst`). The prover's threads give one more
condition on a placement (`threadOK`).

**Schedules.** `stage1` (typed zerocheck on layers 11–12, wiring on 13–14; `τ` drawn after the tree head; the
wiring's `vs, rv` and the accumulator `κ, hs, t` follow the wiring's last round) and `stage2` (also the sponge:
middle chain on layer 0, the three sponge layers and input end on layers 1–10, link on 15–16; the sponge caller,
core head and link draws after the tree head).
-/

set_option autoImplicit false

namespace Lvm6.Ride

open Lvm6.V (Item Lev)

/-! ## Entries and the compact front -/

/-- A schedule entry: an item with all values stored, or `E (ks.length)` with the compact kind of each value. -/
inductive Ent
  | i (x : Item)
  | e (ks : List Nat)
deriving Repr, Inhabited

namespace Ent

/-- The entry as `Lvm6.V`'s item. -/
def item : Ent → Item
  | .i x => x
  | .e ks => .E ks.length

/-- The kinds of the entry's 8-byte front words (`0` stored, `1` coded nonce, `2` repeat, `3` derived). -/
def kinds (L : List Lev) : Ent → List Nat
  | .i (.E k) => List.replicate (2 * k) 0
  | .i (.K k) => List.replicate k 0
  | .i (.cap j) => List.replicate (4 * 2 ^ (L.getD j default).lv) 0
  | .i (.G _) => [1]
  | .i (.pos _ _) => [1]
  | .i _ => []
  | .e ks => ks.flatMap fun k => [k, k]

/-- Values of the entry, and of them those stored on the wire. -/
def vals (x : Ent) : Nat := match x.item with
  | .E k => k
  | _ => 0

def storedVals : Ent → Nat
  | .e ks => ks.count 0
  | .i (.E k) => k
  | .i _ => 0

end Ent

def zs (n : Nat) : List Nat := List.replicate n 0

def repE (n : Nat) (l : List Ent) : List Ent := (List.replicate n l).flatten

def itemsOf (S : List Ent) : List Item := S.map Ent.item

def L17 : List Lev := V.levs17

/-- The expanded front's words: the header (`|HDR| / 8`), then every entry's. -/
def frontKinds (S : List Ent) : List Nat := zs (hdrLen P17 / 8) ++ S.flatMap (Ent.kinds L17)

/-- `frontSegs` as one kind per word. -/
def expandSegs (segs : List (Nat × Nat)) : List Nat :=
  segs.flatMap fun p => if p.1 = 2 then [2] else List.replicate p.2 p.1

def storedW (S : List Ent) : Nat := (frontKinds S).count 0
def codedW (S : List Ent) : Nat := (frontKinds S).count 1
def repeatW (S : List Ent) : Nat := (frontKinds S).count 2
def derivedW (S : List Ent) : Nat := (frontKinds S).count 3

/-- The compact proof's parts that do not depend on the front: the checkpoint (32), the coded-nonce reservation
(480) and the shared openings frame (90,624 at S4: the Mask24 frame), read off ALLCS's layout constants. -/
def ckLen : Nat := Multiproof.SmallCaps.streamByte - Multiproof.SmallCaps.ckByte
def streamRes : Nat := Multiproof.SmallCaps.shortFrontBytes - Multiproof.SmallCaps.streamByte
def openFrame : Nat := Multiproof.SmallCaps.packedBytes - Multiproof.SmallCaps.shortFrontBytes

/-- The openings frame at S4 (Mask24): now the same as `openFrame` (the stage-1 dense front carries the S4 frame, 90,624). -/
def openFrame4 : Nat := openFrame

/-- The shorter coded-nonce stream reserve: 396 B at H(0)'s 739 coded nonces (the rule of
`directions/M-x1/SIZING.md`, which gave 414 B at S4's 776: the least whole number of bytes whose tail probability per
proof is at most S4's). -/
def streamResShort : Nat := 396

/-- **The compact proof size** (S4, Mask24 frame): the stored words, the checkpoint, the stream reservation, the
openings. -/
def packedOf (S : List Ent) : Nat := 8 * storedW S + ckLen + streamRes + openFrame4

/-- Stage 2 uses a smaller shared openings frame. Its front, including the nonce stream, is unchanged. -/
def openFrameShort : Nat := openFrame4 - 896

/-- The compact proof size with the shorter reserves (`SmallCapsDense2.consts2`). -/
def packedOfShort (S : List Ent) : Nat := 8 * storedW S + ckLen + streamResShort + openFrameShort

def firstIdx (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = k then 0 else firstIdx k xs + 1

def lastIdx (k : Nat) (l : List Nat) : Nat :=
  ((List.range l.length).zip l).foldl (fun a p => if p.2 = k then p.1 else a) 0

/-- The tail: the nine rounds after the last opening, 45 front words. -/
def tailW : Nat := 45

def fillLoOf (S : List Ent) : Nat := 8 * firstIdx 3 (frontKinds S)
def fillHiOf (S : List Ent) : Nat :=
  8 * (lastIdx 3 ((frontKinds S).take ((frontKinds S).length - tailW)) + 1)
def tailLoOf (S : List Ent) : Nat := 8 * ((frontKinds S).length - tailW)

/-- Raw proof length `|π|` and the query count `qS` (`Lvm6Format`'s `piLenOf`, `qSOf`). -/
def piLenS (S : List Ent) : Nat := hdrLen P17 + V.bytesOf L17 (itemsOf S)
def qSS (S : List Ent) : Nat := 2 + V.queriesOf L17 (itemsOf S)
def noncesS (S : List Ent) : Nat := V.noncesOf (itemsOf S)
def rawVals (S : List Ent) : Nat := (S.map Ent.vals).sum
def storedVals (S : List Ent) : Nat := (S.map Ent.storedVals).sum

/-- How many `G g` (and position groups at grind `g`) a schedule has, for the grinds that occur. -/
def grindHist (S : List Ent) : List (Nat × Nat) :=
  [1, 2, 3, 4, 5, 6, 9, 13, 16, 17].map fun g =>
    (g, ((itemsOf S).filter fun x => match x with
      | .G h => h == g
      | .pos _ h => h == g
      | _ => false).length)

/-! ## The parts of ALLCS's schedule, with the compact kinds -/

def s61E : List Ent := [.i (.cap 0), .i .B, .i (.G 17), .i (.D 21), .e (zs 1)]

/-- The tree head: `δ`, `ρ`, `D⁰ D¹`, `u`, `o₄ … o₂₄` (derived), the lane point. -/
def headE : List Ent :=
  [.i (.K 4), .i (.G 5), .i (.D 16), .e (zs 8), .i (.G 1), .e (List.replicate 21 3), .i (.G 3), .i (.D 4)]

/-- The tree's input end: 8 rounds, 64 slices (the first derived). -/
def tendE : List Ent := repE 8 [.e (zs 2), .i (.G 2)] ++ [.e (3 :: zs 63)]

def tauE : List Ent := List.replicate 20 (.i (.G 1))
def callerE : List Ent := List.replicate 12 (.i (.G 1)) ++ [.e (zs 25)]
/-- The sponge core head (S4): `r_seg ∈ E^2`, `r_lane ∈ E^5` (`G 4, D 6`), `c_st`. -/
def coreHeadE : List Ent := [.i (.G 4), .i (.D 6), .e (zs 1)]
def spLayerE : List Ent :=
  repE 14 [.e (zs 2), .i (.G 2)] ++ repE 11 [.e (zs 3), .i (.G 2)] ++ [.e [3, 0, 0], .i (.G 2)]
def coreE : List Ent :=
  coreHeadE ++ repE 6 spLayerE ++ repE 8 [.e (zs 2), .i (.G 2)] ++ [.e [3]] ++
    repE 8 [.e (zs 2), .i (.G 2)] ++ [.e (3 :: zs 63)]
def linkDrawsE : List Ent := List.replicate 17 (.i (.G 1))
def linkE : List Ent := linkDrawsE ++ repE 12 [.e (zs 2), .i (.G 2)] ++ [.e [3, 0, 0, 0]]
/-- Zerocheck (its first round's second value repeats the first), `A B C` (one derived), `γ`, wiring, `vs`, `rv`. -/
def zcWireE : List Ent :=
  [.e [0, 2], .i (.G 2)] ++ repE 19 [.e (zs 2), .i (.G 2)] ++ [.e [3, 0, 0], .i (.G 2)] ++
    repE 21 [.e (zs 2), .i (.G 2)] ++ [.e (zs 4), .e (zs 4)]
/-- A23: `κ`, the line `hs` (first value a repeat of a header word, second derived), `t`. -/
def accE : List Ent := [.i (.G 1), .i (.G 1), .e ([2, 3] ++ zs 42), .i (.G 6)]
def s65E : List Ent := [.i .B, .i (.G 13), .i (.D 32)]
def foldE : List Ent := [.e (zs 4), .i (.G 9), .i (.D 1)]
def s66E : List Ent :=
  repE 5 foldE ++
    [.e (zs 5), .i .B, .i (.cap 1), .i .B, .i (.G 16), .i (.D 16), .e (zs 1), .i (.pos 0 17), .i (.D 1),
      .i (.open 0)] ++
    repE 4 foldE ++
    [.e (zs 4), .i .B, .i (.cap 2), .i .B, .i (.G 16), .i (.D 12), .e (zs 1), .i (.pos 1 16), .i (.D 1),
      .i (.open 1)] ++
    repE 4 foldE ++ [.e (zs 516), .i .B, .i (.pos 2 16), .i (.open 2)] ++ repE 9 [.e [3, 3], .i (.G 2)]

/-! ## Riders -/

/-- The sub-chains that ride: typed zerocheck and wiring; the sponge core's six layers (S4: `spL0..5`, 14
equality-mode and 11 plain cubic rounds each), its input end (`spEnd`, 8 plain quadratic rounds from the last
layer's claim), its middle chain (`spOut`, 8 plain quadratic rounds from `c_st`); the link (12 plain quadratic
rounds from 0). -/
inductive Rider
  | zc | wire | spL0 | spL1 | spL2 | spL3 | spL4 | spL5 | spEnd | spOut | link
deriving DecidableEq, Repr, Inhabited

namespace Rider

def len : Rider → Nat
  | .zc => 20 | .wire => 21 | .spL0 => 25 | .spL1 => 25 | .spL2 => 25 | .spL3 => 25 | .spL4 => 25
  | .spL5 => 25 | .spEnd => 8 | .spOut => 8 | .link => 12

/-- Values round `k` sends today (`R(2, 2)` or `R(3, 2)`). -/
def vals : Rider → Nat → Nat
  | .spL0, k | .spL1, k | .spL2, k | .spL3, k | .spL4, k | .spL5, k => if k < 14 then 2 else 3
  | _, _ => 2

/-- Degree of round `k` in plain form: an equality-mode round `eq(p_i, x)·g(x)` with `g` quadratic is cubic; the
sponge's position rounds are cubic; wiring, sponge ends and link are quadratic. -/
def deg : Rider → Nat → Nat
  | .zc, _ | .spL0, _ | .spL1, _ | .spL2, _ | .spL3, _ | .spL4, _ | .spL5, _ => 3
  | _, _ => 2

/-- What is sent after a sub-chain's last round (and what the split reads): `A B C` and `γ`; `vs`, `rv` and
A23 (`κ`, `hs`, `t`, moved here: `vs rv` then a host round would make a chain query of 216 bytes, a leaf's
length); a sponge layer's `t₀ t₁ t₂` and `β`; the 64 slices; `c_out`; the link's four values. Every value is
stored: the sub-chain's own check is now part of a host check, which recovers the host's `t₀`. -/
def ends : Rider → List Ent
  | .zc => [.e (zs 3), .i (.G 2)]
  | .wire => [.e (zs 4), .e (zs 4)] ++ accE
  | .spL0 | .spL1 | .spL2 | .spL3 | .spL4 | .spL5 => [.e (zs 3), .i (.G 2)]
  | .spEnd => [.e (zs 64)]
  | .spOut => [.e (zs 1)]
  | .link => [.e (zs 4)]

/-- The sub-chain whose end values a sub-chain's start claim needs (the others start from the preamble:
`τ`; the caller's point and `Y` values, the core head's `sl`, `c_st`; the link's 17 draws). -/
def after : Rider → Option Rider
  | .wire => some .zc
  | .spL1 => some .spL0
  | .spL2 => some .spL1
  | .spL3 => some .spL2
  | .spL4 => some .spL3
  | .spL5 => some .spL4
  | .spEnd => some .spL5
  | _ => none

end Rider

/-- Rider rounds `k₀ … k₀+n−1` of `r` ride cubic host rounds `h₀ … h₀+n−1` of tree layer `layer`. -/
structure Stretch where
  r : Rider
  layer : Nat
  h₀ : Nat
  n : Nat
  k₀ : Nat
deriving DecidableEq, Repr

/-- Riders in flight at layer `L`'s close: stretches on `L` that do not end their sub-chain. -/
def inflight (P : List Stretch) (L : Nat) : Nat :=
  (P.filter fun s => s.layer == L && decide (s.k₀ + s.n < s.r.len)).length

def joinsAt (P : List Stretch) (L h : Nat) : List Ent :=
  (P.filter fun s => s.layer == L && s.h₀ == h).map fun _ => .i (.G 1)

def endsAt (P : List Stretch) (L h : Nat) : List Ent :=
  (P.filter fun s => s.layer == L && s.h₀ + s.n == h + 1 && s.k₀ + s.n == s.r.len).flatMap (·.r.ends)

/-! ## Host-layer kinds

A schedule's tree layers are of two kinds (`LKind`), given per layer by `kd : Nat → LKind`. Every definition
below that depends on the host layer takes `kd`; today's names are the instance `kd = kdK` (every layer `K`), and
the `…_inst` theorems below state that this instance is today's definition, word for word. -/

/-- The kind of a tree layer as host. `K`: today's position stage (eleven cubic position rounds, the close
`t₀ t₁ t₂`, `β`). `H`: the H(0) position stage (six cubic `z` rounds h0–5, then three quadratic slot rounds h6–8
of the sumcheck `Σ_{s<16} A(s)B(s)`, the pivot `m₀ m₁`, `β`). -/
inductive LKind
  | K | H
deriving DecidableEq, Repr, Inhabited

/-- Today's kinds: every layer `K`. -/
def kdK (_ : Nat) : LKind := .K

/-- Host rounds after the 14 equality rounds. -/
def nHost : LKind → Nat
  | .K => 11
  | .H => 9

/-- A host round's own degree: `K` cubic; `H` cubic on the `z` rounds h0–5, quadratic on the slot rounds h6–8. -/
def hDeg : LKind → Nat → Nat
  | .K, _ => 3
  | .H, h => if h < 6 then 3 else 2

/-- The riders of host round `h` of layer `L`, with their round index. -/
def ridersAt (P : List Stretch) (L h : Nat) : List (Rider × Nat) :=
  P.filterMap fun s => if s.layer = L ∧ s.h₀ ≤ h ∧ h < s.h₀ + s.n then some (s.r, s.k₀ + (h - s.h₀)) else none

/-- **The degree of host round `h` of layer `L` after combining** (`s_host + Σ μ_r s_r`): the host's own degree
and every rider round's plain degree. A cubic rider on a quadratic slot round makes that round cubic. -/
def hostDegK (kd : Nat → LKind) (L h : Nat) (rs : List (Rider × Nat)) : Nat :=
  (rs.map fun rk ↦ rk.1.deg rk.2).foldl max (hDeg (kd L) h)

/-- Host round `h` of layer `L`: at `K` three values, layer 0's last three vacuous (derived,
`GkrAdvice.layerPre`); at `H` the combined message's `hostDegK` values (two, three with a cubic rider). -/
def roundKindsK (kd : Nat → LKind) (P : List Stretch) (L h : Nat) : List Nat :=
  match kd L with
  | .K => if L = 0 ∧ 8 ≤ h then [3, 3, 3] else zs 3
  | .H => zs (hostDegK kd L h (ridersAt P L h))

/-- Host round `h` of layer `L` (`K`): layer 0's last three are vacuous (derived, `GkrAdvice.layerPre`). -/
def roundKinds (L h : Nat) : List Nat := roundKindsK kdK [] L h

/-- **The pivot of an H(0) layer**: `m₀ = A(ρ',0)`, `m₁ = A(ρ',1)`, both stored (the folded claim
`v + β(m₀ + β(m₁ + c₁))` has no relation from which the verifier could derive either), then the `m` held rider
claims (the subtraction rule, as `closeOfA`: no rider claim is derivable either). `β` binds no host variable, so the
pivot carries no rider. -/
def pivotOf (P : List Stretch) (L : Nat) : Ent := .e (zs (2 + inflight P L))

/-- A layer's close: `K` today's `t₀ t₁ t₂` (division rule); `H` the pivot. -/
def closeOfK (kd : Nat → LKind) (P : List Stretch) (L : Nat) : Ent :=
  match kd L with
  | .K => if inflight P L = 0 then .e [3, 0, 0] else .e (zs (2 + inflight P L))
  | .H => pivotOf P L

def closeOf (P : List Stretch) (L : Nat) : Ent := closeOfK kdK P L

/-- **A tree layer of kind `kd L` as host**: the head and 14 equality rounds (both kinds), the `nHost` host rounds
with joins before and ends after each, the close and `β`. -/
def hostLayerK (kd : Nat → LKind) (P : List Stretch) (L : Nat) : List Ent :=
  [.e (3 :: zs 46), .i (.G 6)] ++ repE 14 [.e (zs 2), .i (.G 2)] ++
    (List.range (nHost (kd L))).flatMap
      (fun h => joinsAt P L h ++ [.e (roundKindsK kd P L h), .i (.G 2)] ++ endsAt P L h) ++
    [closeOfK kd P L, .i (.G 2)]

/-- **A tree layer as host** (`treeLayerTape 14` with riders). -/
def hostLayer (P : List Stretch) (L : Nat) : List Ent := hostLayerK kdK P L

def treeEK (kd : Nat → LKind) (P : List Stretch) (pre : List Ent) : List Ent :=
  headE ++ pre ++ (List.range 24).flatMap (hostLayerK kd P) ++ tendE

/-- The tree batch with riders `P`, the riders' preamble `pre` after the tree head. -/
def treeE (P : List Stretch) (pre : List Ent) : List Ent := treeEK kdK P pre

/-- `(layer, host round, riders)` for every hosting round, at layer kinds `kd`. -/
def hostTableK (kd : Nat → LKind) (P : List Stretch) : List (Nat × Nat × List (Rider × Nat)) :=
  ((List.range 24).flatMap fun L => (List.range (nHost (kd L))).map fun h => (L, h, ridersAt P L h)).filter
    fun x => !x.2.2.isEmpty

/-- **Which rider round sits on which host round**: `(layer, host round, riders)` for every hosting round. -/
def hostTable (P : List Stretch) : List (Nat × Nat × List (Rider × Nat)) := hostTableK kdK P

def crossings (P : List Stretch) : Nat := ((List.range 24).map (inflight P)).sum

/-- Values the riders' rounds send today (all saved). -/
def riderVals (P : List Stretch) : Nat :=
  (P.map fun s => ((List.range s.n).map fun j => s.r.vals (s.k₀ + j)).sum).sum

/-! ## Checks of a placement -/

/-- Host rounds that can carry riders: `K` eleven (layer 0 eight: its last three are vacuous); `H` nine. -/
def usableK (kd : Nat → LKind) (L : Nat) : Nat :=
  match kd L with
  | .K => if L = 0 then 8 else 11
  | .H => 9

def usable (L : Nat) : Nat := usableK kdK L

def chainOK (len : Nat) : List Stretch → Nat → Nat → Bool
  | [], k, _ => k == len
  | s :: ss, k, l => s.k₀ == k && decide (l ≤ s.layer) && decide (0 < s.n) && chainOK len ss (k + s.n) (s.layer + 1)

def allRiders : List Rider := [.zc, .wire, .spL0, .spL1, .spL2, .spL3, .spL4, .spL5, .spEnd, .spOut, .link]

/-- Every rider that rides covers its rounds `0 … len−1` once, in host order, at most one stretch a layer. -/
def coversOK (P : List Stretch) : Bool :=
  allRiders.all fun r => let ss := P.filter (·.r == r); ss.isEmpty || chainOK r.len ss 0 0

/-- Stretches lie inside the hosting cubic rounds (not on layer 0's vacuous ones), before the tree's end. -/
def boundsOKK (kd : Nat → LKind) (P : List Stretch) : Bool :=
  P.all fun s => decide (s.layer < 24) && decide (s.h₀ + s.n ≤ usableK kd s.layer)

def boundsOK (P : List Stretch) : Bool := boundsOKK kdK P

/-- No host round's degree rises: every rider round is at most cubic in plain form. -/
def degOK (P : List Stretch) : Bool :=
  P.all fun s => (List.range s.n).all fun j => decide (s.r.deg (s.k₀ + j) ≤ 3)

def firstPos (P : List Stretch) (r : Rider) : Nat :=
  match P.find? (·.r == r) with
  | some s => 11 * s.layer + s.h₀
  | none => 0

def lastPos (P : List Stretch) (r : Rider) : Nat :=
  (P.filter (·.r == r)).foldl (fun _ s => 11 * s.layer + s.h₀ + s.n) 0

/-- **A rider's start needs only values already in the transcript**: a sub-chain that needs another's end
values starts after that one's last round (ends are emitted after the round, joins before the next). -/
def depsOK (P : List Stretch) : Bool :=
  P.all fun s => match s.r.after with
    | none => true
    | some r' => P.any (·.r == r') && decide (lastPos P r' ≤ firstPos P s.r)

/-! ## The prover's threads (not a soundness condition: what the prover can run) -/

/-- **The prover's rider threads, each in the order it runs its riders.** This table mirrors the prover
(`keccak_gkr/src/ride.rs`, `Rider::thread`: 0 the typed riders, 1 the sponge's caller and core, 2 the sponge's
link; thread 1 runs the middle chain `spOut` to its end before the sponge layers, `unpacked.rs`). A thread hands
the host one round at a time, so two riders of one thread cannot ride the same host round. `depsOK` does not
see this: `spL0` has no `after`. -/
def threadSeqs : List (List Rider) :=
  [[.zc, .wire], [.spOut, .spL0, .spL1, .spL2, .spL3, .spL4, .spL5, .spEnd], [.link]]

/-- A rider's prover thread (the prover's `Rider::thread`, case for case). -/
def threadOf : Rider → Nat
  | .zc | .wire => 0
  | .link => 2
  | _ => 1

def distinctB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && distinctB l

/-- **The thread rule**: on every hosting round the riders' threads are distinct, and the riders of one thread
that ride come in the thread's order, each starting at or after the last round of the one before. -/
def threadOK (kd : Nat → LKind) (P : List Stretch) : Bool :=
  (hostTableK kd P).all (fun x => distinctB (x.2.2.map fun rk => threadOf rk.1)) &&
    threadSeqs.all fun rs =>
      let ps := rs.filter fun r => P.any (·.r == r)
      (ps.zip ps.tail).all fun ab => decide (lastPos P ab.1 ≤ firstPos P ab.2)

/-- At most two riders on a host round (the prover's `on: [_; 2]`). -/
def occOK (kd : Nat → LKind) (P : List Stretch) : Bool :=
  (hostTableK kd P).all fun x => decide (x.2.2.length ≤ 2)

/-! ## The schedules -/

/-- **ALLCS's schedule** (P17, compact format of `SmallCapsDense`). -/
def cur : List Ent :=
  s61E ++ treeE [] [] ++ callerE ++ coreE ++ linkE ++ tauE ++ zcWireE ++ accE ++ s65E ++ s66E

/-- Stage 1: zerocheck rounds 1–11 on layer 11, 12–20 on layer 12 rounds 1–9; wiring rounds 1–11 on layer 13,
12–21 on layer 14 rounds 1–10. -/
def P1 : List Stretch :=
  [⟨.zc, 11, 0, 11, 0⟩, ⟨.zc, 12, 0, 9, 11⟩, ⟨.wire, 13, 0, 11, 0⟩, ⟨.wire, 14, 0, 10, 11⟩]

/-- **Stage 2 at S4** (the design's P2s4, `directions/M-x2/DESIGN.md` §1): stage 1, and the sponge: middle chain
on layer 0 (rounds 1–8); the six sponge layers packed on the host rounds of layers 1–14 (each starts on the host
round after its predecessor's last); the input end on layer 14 rounds 8–11 and layer 15 rounds 1–4; the link on
layer 15 and round 1 of 16. Host rounds are shared on layers 11–15. -/
def P2 : List Stretch :=
  P1 ++ [⟨.spOut, 0, 0, 8, 0⟩,
    ⟨.spL0, 1, 0, 11, 0⟩, ⟨.spL0, 2, 0, 11, 11⟩, ⟨.spL0, 3, 0, 3, 22⟩,
    ⟨.spL1, 3, 3, 8, 0⟩, ⟨.spL1, 4, 0, 11, 8⟩, ⟨.spL1, 5, 0, 6, 19⟩,
    ⟨.spL2, 5, 6, 5, 0⟩, ⟨.spL2, 6, 0, 11, 5⟩, ⟨.spL2, 7, 0, 9, 16⟩,
    ⟨.spL3, 7, 9, 2, 0⟩, ⟨.spL3, 8, 0, 11, 2⟩, ⟨.spL3, 9, 0, 11, 13⟩, ⟨.spL3, 10, 0, 1, 24⟩,
    ⟨.spL4, 10, 1, 10, 0⟩, ⟨.spL4, 11, 0, 11, 10⟩, ⟨.spL4, 12, 0, 4, 21⟩,
    ⟨.spL5, 12, 4, 7, 0⟩, ⟨.spL5, 13, 0, 11, 7⟩, ⟨.spL5, 14, 0, 7, 18⟩,
    ⟨.spEnd, 14, 7, 4, 0⟩, ⟨.spEnd, 15, 0, 4, 4⟩, ⟨.link, 15, 0, 11, 0⟩, ⟨.link, 16, 0, 1, 11⟩]

def stage1 : List Ent := s61E ++ treeE P1 tauE ++ callerE ++ coreE ++ linkE ++ s65E ++ s66E

def stage2 : List Ent := s61E ++ treeE P2 (tauE ++ callerE ++ coreHeadE ++ linkDrawsE) ++ s65E ++ s66E

/-- The chain position of the checkpoint: the seed and every chain query before the opening phase. -/
def ckChainOf (S : List Ent) : Nat := 1 + V.queriesOf L17 (itemsOf S) - V.queriesOf L17 (itemsOf s66E)

/-! ## ALLCS's constants (S4 removed the `cur`/`stage1`/`stage2` count theorems of the `D = 3, S = 8` schedule:
no other module used them; the deployed schedule's counts are `Lvm6RideSound.stageA_counts`) -/

theorem cur_words : ckLen = 32 ∧ streamRes = 480 ∧ openFrame = 90624 ∧ openFrame4 = 90624 := by
  decide +kernel

/-! ## The placements are well formed -/

theorem P1_ok : coversOK P1 = true ∧ boundsOK P1 = true ∧ degOK P1 = true ∧ depsOK P1 = true ∧
    crossings P1 = 2 ∧ P1.length = 4 ∧ riderVals P1 = 82 := by
  decide +kernel

theorem P2_ok : coversOK P2 = true ∧ boundsOK P2 = true ∧ degOK P2 = true ∧ depsOK P2 = true ∧
    crossings P2 = 17 ∧ P2.length = 28 ∧ riderVals P2 = 504 := by
  decide +kernel

/-- The opening part is untouched: the same `s66` items end every schedule. -/
theorem openings_same : (itemsOf cur).drop ((itemsOf cur).length - (itemsOf s66E).length) = itemsOf s66E ∧
    (itemsOf stage1).drop ((itemsOf stage1).length - (itemsOf s66E).length) = itemsOf s66E ∧
    (itemsOf stage2).drop ((itemsOf stage2).length - (itemsOf s66E).length) = itemsOf s66E := by
  decide +kernel

/-- The two thread tables agree: `threadSeqs` lists every rider once, under its `threadOf`. -/
theorem threadSeqs_ok : (List.range 3).all (fun i => (threadSeqs.getD i []).all fun r => threadOf r == i) = true ∧
    (threadSeqs.flatten).length = allRiders.length ∧ allRiders.all (fun r => threadSeqs.flatten.contains r) = true := by
  decide +kernel

/-- The prover can run today's placements: the thread rule and at most two riders a round. -/
theorem P2_thread : threadOK kdK P1 = true ∧ occOK kdK P1 = true ∧ threadOK kdK P2 = true ∧
    occOK kdK P2 = true := by
  decide +kernel

/-! ## Today's definitions are the instance `kdK` (every layer `K`), word for word -/

theorem roundKinds_inst (L h : Nat) : roundKinds L h = if L = 0 ∧ 8 ≤ h then [3, 3, 3] else zs 3 := rfl

theorem closeOf_inst (P : List Stretch) (L : Nat) :
    closeOf P L = if inflight P L = 0 then .e [3, 0, 0] else .e (zs (2 + inflight P L)) := rfl

theorem hostLayer_inst (P : List Stretch) (L : Nat) :
    hostLayer P L = [.e (3 :: zs 46), .i (.G 6)] ++ repE 14 [.e (zs 2), .i (.G 2)] ++
      (List.range 11).flatMap (fun h => joinsAt P L h ++ [.e (roundKinds L h), .i (.G 2)] ++ endsAt P L h) ++
      [closeOf P L, .i (.G 2)] := rfl

theorem treeE_inst (P : List Stretch) (pre : List Ent) :
    treeE P pre = headE ++ pre ++ (List.range 24).flatMap (hostLayer P) ++ tendE := rfl

theorem hostTable_inst (P : List Stretch) :
    hostTable P = ((List.range 24).flatMap fun L => (List.range 11).map fun h => (L, h, ridersAt P L h)).filter
      fun x => !x.2.2.isEmpty := rfl

theorem usable_inst (L : Nat) : usable L = if L = 0 then 8 else 11 := rfl

theorem boundsOK_inst (P : List Stretch) :
    boundsOK P = P.all fun s => decide (s.layer < 24) && decide (s.h₀ + s.n ≤ usable s.layer) := rfl

/-! ## Printed tables (build log) -/

def phases (S : List (String × List Ent)) : List (String × Nat × Nat × Nat × Nat) :=
  S.map fun p => (p.1, rawVals p.2, storedVals p.2, V.queriesOf L17 (itemsOf p.2), noncesS p.2)


end Lvm6.Ride
