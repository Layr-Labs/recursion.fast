/-
  Wave 1A 1-rider-per-round Stage 2H Ride + FROB6 schedule (`Lvm6.RideH1`).

  All 8 sub-chains (`spOut`, `spL0`, `spL1`, `spL2`, `spEnd`, `link`, `zc`, `wire` for `D = 3, S = 8`
  multi-segment sponge + typed phases under `FROB6`) ride inside the unpacked H(0) tree's 215 host rounds
  with ZERO overlaps, ZERO 2-rider rounds, ZERO degree bumps, ZERO pause-weights (immediate split after
  each segment), and 20 crossings.
-/
import Lvm6FormatP17
import Lvm6AsmFrob6

set_option autoImplicit false

namespace Lvm6.RideH1

open Lvm6 (Shape Item rep rnd hdrLen)

/-- The 8 sub-chains riding the H(0) tree in Wave 1A (`D = 3, S = 8` sponge + typed + `FROB6`). -/
inductive Rider1
  | spOut | spL0 | spL1 | spL2 | spEnd | link | zc | wire
  deriving DecidableEq, Repr, Inhabited

namespace Rider1

/-- Number of sumcheck rounds of each rider. -/
def len : Rider1 → ℕ
  | .spOut => 8
  | .spL0 | .spL1 | .spL2 => 26
  | .spEnd => 8
  | .link => 12
  | .zc => 20
  | .wire => 21

/-- Plain degree of each rider's rounds (`3` for cubic `spL0..2` and `zc`, `2` for quadratic others). -/
def deg : Rider1 → ℕ
  | .spL0 | .spL1 | .spL2 | .zc => 3
  | _ => 2

/-- End items emitted immediately after a rider's last round (under `FROB6`, `spEnd` emits only `[.E 1]`). -/
def endItems : Rider1 → List Item
  | .spOut => [.E 1]
  | .spL0 | .spL1 | .spL2 => [.E 3, .G 2]
  | .spEnd => [.E 1]
  | .link => [.E 4]
  | .zc => [.E 3, .G 2]
  | .wire => [.E 4, .E 4, .G 1, .G 1, .E 44, .G 6]

/-- Precedence dependency (must finish strictly before this rider starts). -/
def after : Rider1 → Option Rider1
  | .spL0 => some .spOut
  | .spL1 => some .spL0
  | .spL2 => some .spL1
  | .spEnd => some .spL2
  | .wire => some .zc
  | _ => none

end Rider1

/-- One contiguous segment of a host stage (`plain m` = host-only rounds; `ride r k₀ m fin` = join `G 1`,
`m` combined rounds of `r` starting at `k₀`, then immediate split `E 1` if `!fin` or `r.endItems` if `fin`). -/
inductive Seg
  | plain (m : ℕ)
  | ride (r : Rider1) (k₀ m : ℕ) (fin : Bool)
  deriving DecidableEq, Repr, Inhabited

def Seg.rounds : Seg → ℕ
  | .plain m => m
  | .ride _ _ m _ => m

/-- Transcript items of one segment at host round degree `d` (`3` for L0/z, `2` for slot). -/
def segItems (d : ℕ) : Seg → List Item
  | .plain m => rep m (rnd d 2)
  | .ride _ _ m false => [.G 1] ++ rep m (rnd d 2) ++ [.E 1]
  | .ride r _ m true => [.G 1] ++ rep m (rnd d 2) ++ r.endItems

def segsItems (d : ℕ) (ss : List Seg) : List Item := ss.flatMap (segItems d)

/-- Layer 0 usable host plan (8 cubic rounds): `spOut` rides all 8 rounds with 0 crossings. -/
def l0Plan : List Seg := [.ride .spOut 0 8 true]

/-- Ordinary layer `L ∈ 1..23` `z`-stage plan (6 cubic rounds each). -/
def zPlan : ℕ → List Seg
  | 1  => [.ride .spL0 0 6 false]
  | 2  => [.ride .spL0 6 6 false]
  | 3  => [.ride .spL0 12 6 false]
  | 4  => [.ride .spL0 18 6 false]
  | 5  => [.ride .spL0 24 2 true, .ride .spL1 0 4 false]
  | 6  => [.ride .spL1 4 6 false]
  | 7  => [.ride .spL1 10 6 false]
  | 8  => [.ride .spL1 16 6 false]
  | 9  => [.ride .spL1 22 4 true, .ride .spL2 0 2 false]
  | 10 => [.ride .spL2 2 6 false]
  | 11 => [.ride .spL2 8 6 false]
  | 12 => [.ride .spL2 14 6 false]
  | 13 => [.ride .spL2 20 6 true]
  | 14 => [.ride .zc 0 6 false]
  | 15 => [.ride .zc 6 6 false]
  | 16 => [.ride .zc 12 6 false]
  | 17 => [.ride .zc 18 2 true, .ride .spEnd 0 4 false]
  | 18 => [.ride .spEnd 4 4 true, .plain 2]
  | 19 => [.ride .link 0 6 false]
  | 20 => [.ride .link 6 6 true]
  | 21 => [.ride .wire 0 6 false]
  | 22 => [.ride .wire 6 6 false]
  | 23 => [.ride .wire 12 6 false]
  | _  => [.plain 6]

/-- Ordinary layer `L ∈ 1..23` `slot`-stage plan (3 quadratic rounds each). Only layer 23 hosts `wire` 18..21. -/
def sPlan : ℕ → List Seg
  | 23 => [.ride .wire 18 3 true]
  | _  => [.plain 3]

/-- Rider preambles emitted right after the tree head: `τ` (20), `spCaller` (12 + E 25), `spCoreHead` (G 4, D 7, E 1),
`spLinkDraws` (17). -/
def preRidersItems : List Item :=
  rep 20 [.G 1] ++ (rep 12 [.G 1] ++ [.E 25]) ++ [.G 4, .D 7, .E 1] ++ rep 17 [.G 1]

/-- Tree head items (`κ = 18`, `logN = 17`). -/
def treeHeadItems : List Item :=
  [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21, .G 3, .D 4]

/-- One tree layer's items in Wave 1A (`L = 0`: `layerNoRmfe` with `l0Plan`; `L ≥ 1`: `layerNoRmfeH` with `zPlan L`, `sPlan L`). -/
def layerItemsH1 (L : ℕ) : List Item :=
  if L = 0 then
    rep 18 (rnd 2 2) ++ segsItems 3 l0Plan ++ rep 3 (rnd 3 2) ++ [.E 3, .G 2]
  else
    rep 18 (rnd 2 2) ++ segsItems 3 (zPlan L) ++ segsItems 2 (sPlan L) ++ [.E 2, .G 2]

/-- All 24 host layers + 4-round no-RMFE tree end (no `E 64`) + `frobEnd6` (`G 1` + 6×`[E 1, G 1]`). -/
def midItemsH1 : List Item :=
  treeHeadItems ++ preRidersItems ++ ((List.range 24).flatMap layerItemsH1) ++
    rep 4 (rnd 2 2) ++ Lvm6.AsmFrob6.frobEndItems

/-- Full Wave 1A schedule (`§6.1 commit`, `midItemsH1` = ridden tree+sponge+typed+FROB6, `§6.5 batchOnly6`, `§6.6 WHIR`). -/
def schedH1 (sh : Shape) : List Item :=
  sh.commitPart ++ midItemsH1 ++ [.B, .G sh.gRing] ++ sh.openPart

/-- Static verification of our Wave 1A stage plans: exact round sums, zero degree bumps, exact coverage & order. -/
def allSegsTagged : List (ℕ × Seg) :=
  l0Plan.map (0, ·) ++
    ((List.range' 1 23).flatMap fun L ↦ (zPlan L).map (3, ·) ++ (sPlan L).map (2, ·))

def stageSumsOK : Bool :=
  ((l0Plan.map Seg.rounds).sum == 8) &&
  (List.range' 1 23).all fun L ↦
    ((zPlan L).map Seg.rounds).sum == 6 && ((sPlan L).map Seg.rounds).sum == 3

def degsOK : Bool :=
  allSegsTagged.all fun (hd, s) ↦ match s with
    | .plain _ => true
    | .ride r _ _ _ => decide (r.deg ≤ if hd = 0 then 3 else hd)

def riderTrace (r : Rider1) : List (ℕ × ℕ × Bool) :=
  allSegsTagged.filterMap fun (_, s) ↦ match s with
    | .ride r' k₀ m fin => if r' == r then some (k₀, m, fin) else none
    | .plain _ => none

def coverSeqOK (len : ℕ) (k : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => k == len
  | [(k₀, m, fin)] => k₀ == k && decide (0 < m) && k + m == len && fin
  | (k₀, m, fin) :: rest => k₀ == k && decide (0 < m) && !fin && coverSeqOK len (k + m) rest

def allCoversOK : Bool :=
  ([.spOut, .spL0, .spL1, .spL2, .spEnd, .link, .zc, .wire] : List Rider1).all fun r ↦
    coverSeqOK r.len 0 (riderTrace r)

theorem planOK_W1A : stageSumsOK = true ∧ degsOK = true ∧ allCoversOK = true := by decide +kernel

theorem fsLenOK_W1A : Lvm6.V.fsLenOK Lvm6.P17.levs (schedH1 Lvm6.P17) = true := by decide +kernel

def qS_W1A : ℕ := 2 + Lvm6.V.queriesOf Lvm6.P17.levs (schedH1 Lvm6.P17)
def piLen_W1A : ℕ := hdrLen Lvm6.P17 + Lvm6.V.bytesOf Lvm6.P17.levs (schedH1 Lvm6.P17)
def nonces_W1A : ℕ := Lvm6.V.noncesOf (schedH1 Lvm6.P17)

end Lvm6.RideH1
