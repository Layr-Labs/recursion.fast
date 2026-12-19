-- New for M-c3 (C7 stage 2, package 3): the stage-2 transcript (`stage2A`, subtraction crossing rule) with a label
-- on every entry, its raw-proof byte offset, its expanded-front word offset, its compact stored-byte offset and its
-- chain-query position; the labels are tied to the schedule by `decide` (`wire2_items`, `wire2_front`).
import Lvm6RideSound

/-!
# The stage-2 wire, labelled (`WIRE.md` is printed from this module)

`wire2 : List (String × Ent)` is `stage2A` (`Lvm6RideSound`) with a human label on every entry. `wire2_items` and
`wire2_front` prove that dropping the labels gives exactly `stage2A`'s items and compact-front kinds, so every table
printed from `rows2` is the schedule the soundness and count theorems speak about.

Columns of `rows2`: entry index, raw byte offset in `π` (header included), expanded-front byte offset (8-byte
words, two per `E` value), compact byte offset (stored words only, header included), chain-query position before the
entry (the seed is query 0), item, compact kinds of the values (`s` stored, `r` repeat, `d` derived; run-length), label.
-/

set_option autoImplicit false

namespace Lvm6.Ride.Wire

open Lvm6.V (Item Lev)

abbrev W := List (String × Ent)

def name : Rider → String
  | .zc => "zc" | .wire => "wire" | .spL0 => "spL0" | .spL1 => "spL1" | .spL2 => "spL2"
  | .spL3 => "spL3" | .spL4 => "spL4" | .spL5 => "spL5"
  | .spEnd => "spEnd" | .spOut => "spOut" | .link => "link"

/-- How rider round `k` enters the combined host message (plain form, `Lvm6RideSound.eq_toPlain`). -/
def modeStr : Rider → Nat → String
  | .zc, _ => "eqPre(τ,·)·(1+τ_k+X)·q(X), cubic"
  | .spL0, k | .spL1, k | .spL2, k | .spL3, k | .spL4, k | .spL5, k =>
      if k < 14 then "eqPre(r,·)·(1+r_k+X)·q(X), cubic" else "eqPre(r,c₀..c₁₃)·s(X), cubic"
  | _, _ => "s(X), quadratic (c₃ = 0)"

def labN (pfx : String) (l : List Ent) : W :=
  (List.range l.length).zip l |>.map fun p => (pfx ++ " #" ++ toString p.1, p.2)

/-- What a sub-chain sends after its last round (`Rider.ends`, labelled). -/
def endsW : Rider → W
  | .zc => [("zc end: A B C", .e (zs 3)), ("zc end: γ (wiring batch scalar)", .i (.G 2))]
  | .wire => [("wire end: vs (4)", .e (zs 4)), ("wire end: rv (4)", .e (zs 4)),
      ("A23: κ draw 1", .i (.G 1)), ("A23: κ draw 2", .i (.G 1)),
      ("A23: hs (44 values; first repeats a header word, second derived)", .e ([2, 3] ++ zs 42)),
      ("A23: t (G6)", .i (.G 6))]
  | .spL0 => [("spL0 end: t₀ t₁ t₂", .e (zs 3)), ("spL0 end: β", .i (.G 2))]
  | .spL1 => [("spL1 end: t₀ t₁ t₂", .e (zs 3)), ("spL1 end: β", .i (.G 2))]
  | .spL2 => [("spL2 end: t₀ t₁ t₂", .e (zs 3)), ("spL2 end: β", .i (.G 2))]
  | .spL3 => [("spL3 end: t₀ t₁ t₂", .e (zs 3)), ("spL3 end: β", .i (.G 2))]
  | .spL4 => [("spL4 end: t₀ t₁ t₂", .e (zs 3)), ("spL4 end: β", .i (.G 2))]
  | .spL5 => [("spL5 end: t₀ t₁ t₂", .e (zs 3)), ("spL5 end: β", .i (.G 2))]
  | .spEnd => [("spEnd end: the 64 slices", .e (zs 64))]
  | .spOut => [("spOut end: c_out", .e (zs 1))]
  | .link => [("link end: its 4 values", .e (zs 4))]

def joinsW (P : List Stretch) (L h : Nat) : W :=
  (P.filter fun s => s.layer == L && s.h₀ == h).map fun s =>
    (s!"L{L} join μ[{name s.r}] (G1) for {name s.r} rounds {s.k₀}..{s.k₀ + s.n - 1}", .i (.G 1))

def endsAtW (P : List Stretch) (L h : Nat) : W :=
  (P.filter fun s => s.layer == L && s.h₀ + s.n == h + 1 && s.k₀ + s.n == s.r.len).flatMap fun s => endsW s.r

def roundLab (P : List Stretch) (L h : Nat) : String :=
  let rs := ridersAt P L h
  let base := s!"L{L} pos round {h}: c₀ c₂ c₃ of host"
  if L = 0 ∧ 8 ≤ h then base ++ " (vacuous, all derived)"
  else base ++ String.join (rs.map fun rk => s!" + μ[{name rk.1}]·{name rk.1}[{rk.2}] ({modeStr rk.1 rk.2})")

def inflightW (P : List Stretch) (L : Nat) : List Stretch :=
  P.filter fun s => s.layer == L && decide (s.k₀ + s.n < s.r.len)

def closeLab (P : List Stretch) (L : Nat) : String :=
  match inflightW P L with
  | [] => s!"L{L} close: t₀ (derived) t₁ t₂"
  | ss => s!"L{L} close: t₀ (derived from c + Σμb) t₁ t₂" ++
      String.join (ss.map fun s => s!", b[{name s.r}] = {name s.r}'s claim after its round {s.k₀ + s.n - 1}")

def hostLayerW (P : List Stretch) (L : Nat) : W :=
  [(s!"L{L} head: product (47; first derived)", .e (3 :: zs 46)), (s!"L{L} s (G6)", .i (.G 6))] ++
    (List.range 14).flatMap (fun j => [(s!"L{L} eq round {j}: c₁ c₂", .e (zs 2)), (s!"L{L} eq round {j} challenge", .i (.G 2))]) ++
    (List.range 11).flatMap (fun h => joinsW P L h ++
      [(roundLab P L h, .e (roundKinds L h)), (s!"L{L} pos round {h} challenge", .i (.G 2))] ++ endsAtW P L h) ++
    [(closeLab P L, closeOfA P L), (s!"L{L} β", .i (.G 2))]

/-- The label of an H(0) layer's pivot (`m₀ m₁` stored, then the held rider claims). -/
def pivotLab (P : List Stretch) (L : Nat) : String :=
  s!"L{L} pivot: m₀ m₁" ++
    String.join ((inflightW P L).map fun s => s!", b[{name s.r}] = {name s.r}'s claim after its round {s.k₀ + s.n - 1}")

/-- The label of host round `h` of layer `L` at kinds `kd`. -/
def roundLabK (kd : Nat → LKind) (P : List Stretch) (L h : Nat) : String :=
  match kd L with
  | .K => roundLab P L h
  | .H =>
    let rs := ridersAt P L h
    (if h < 6 then s!"L{L} z round {h}: host" else s!"L{L} slot round {h}: host") ++
      String.join (rs.map fun rk => s!" + μ[{name rk.1}]·{name rk.1}[{rk.2}] ({modeStr rk.1 rk.2})")

/-- The label of layer `L`'s close at kinds `kd`. -/
def closeLabK (kd : Nat → LKind) (P : List Stretch) (L : Nat) : String :=
  match kd L with
  | .K => closeLab P L
  | .H => pivotLab P L

/-- **A host layer of the kind `kd L`, labelled** (`hostLayerAK`'s entries). -/
def hostLayerWK (kd : Nat → LKind) (P : List Stretch) (L : Nat) : W :=
  [(s!"L{L} head: product (47; first derived)", .e (3 :: zs 46)), (s!"L{L} s (G6)", .i (.G 6))] ++
    (List.range 14).flatMap (fun j => [(s!"L{L} eq round {j}: c₁ c₂", .e (zs 2)), (s!"L{L} eq round {j} challenge", .i (.G 2))]) ++
    (List.range (nHost (kd L))).flatMap (fun h => joinsW P L h ++
      [(roundLabK kd P L h, .e (roundKindsK kd P L h)), (s!"L{L} pos round {h} challenge", .i (.G 2))] ++
        endsAtW P L h) ++
    [(closeLabK kd P L, closeOfAK kd P L), (s!"L{L} β", .i (.G 2))]

theorem hostLayerWK_kdK (P : List Stretch) (L : Nat) : hostLayerWK kdK P L = hostLayerW P L := rfl

def headW : W :=
  [("tree head: δ (4 K words)", .i (.K 4)), ("tree head: ρ₀ (G5)", .i (.G 5)), ("tree head: ρ₁..ρ₁₆", .i (.D 16)),
   ("tree head: D⁰ D¹ (8)", .e (zs 8)), ("tree head: u (G1)", .i (.G 1)),
   ("tree head: o₄…o₂₄ (21, derived)", .e (List.replicate 21 3)), ("tree head: lane point ℓ₀ (G3)", .i (.G 3)),
   ("tree head: ℓ₁..ℓ₄", .i (.D 4))]

def tauW : W := (List.range 20).map fun i => (s!"zc preamble: τ{i} (G1)", .i (.G 1))
def callerW : W :=
  (List.range 12).map (fun i => (s!"sponge caller: point r{i} (G1)", .i (.G 1))) ++
    [("sponge caller: 25 values", .e (zs 25))]
def coreHeadW : W :=
  [("sponge core head: G4", .i (.G 4)), ("sponge core head: 6 draws", .i (.D 6)), ("sponge core head: c_st", .e (zs 1))]
def linkDrawsW : W := (List.range 17).map fun i => (s!"link preamble: draw {i} (G1)", .i (.G 1))

def tendW : W :=
  (List.range 8).flatMap (fun j => [(s!"tree input end round {j}: 2 values", .e (zs 2)),
    (s!"tree input end round {j} challenge", .i (.G 2))]) ++
    [("tree input end: 64 slices (first derived)", .e (3 :: zs 63))]

/-- **The stage-2 wire at kinds `kd`, placement `P`, labelled.** -/
def wire2K (kd : Nat → LKind) (P : List Stretch) : W :=
  labN "s61" s61E ++ headW ++ tauW ++ callerW ++ coreHeadW ++ linkDrawsW ++
    (List.range 24).flatMap (hostLayerWK kd P) ++ tendW ++ labN "s65" s65E ++ labN "s66" s66E

/-- **The stage-2 wire, labelled.** -/
def wire2 : W := wire2K kdH PH

def ents (w : W) : List Ent := w.map (·.2)


/-! ## Rows -/

def itemStr : Item → String
  | .E k => s!"E{k}" | .K k => s!"K{k}" | .cap i => s!"cap{i}" | .G g => s!"G{g}" | .D k => s!"D{k}"
  | .B => "B" | .pos i g => s!"pos{i},G{g}" | .«open» i => s!"open{i}"

def kch : Nat → String
  | 0 => "s" | 1 => "c" | 2 => "r" | 3 => "d" | _ => "?"

/-- Run-length kinds: `d s46` (fuel = the list's length). -/
def rleAux : Nat → List Nat → String
  | 0, _ => ""
  | _, [] => ""
  | f + 1, k :: ks =>
    let n := (ks.takeWhile (· == k)).length + 1
    let rest := ks.drop (n - 1)
    let here := if n = 1 then kch k else kch k ++ toString n
    if rest.isEmpty then here else here ++ " " ++ rleAux f rest

def rle (l : List Nat) : String := rleAux l.length l

def kindsStr : Ent → String
  | .e ks => rle ks
  | .i (.E k) => rle (zs k)
  | .i _ => ""

structure Row where
  idx : Nat
  raw : Nat
  front : Nat
  compact : Nat
  query : Nat
  item : String
  kinds : String
  label : String

/-- The rows of a labelled schedule. -/
def rowsOf (w : W) : List Row :=
  let start : Nat × Nat × Nat × Nat × Nat × List Row := (0, hdrLen P17, hdrLen P17, hdrLen P17, 1, [])
  let r := w.foldl (fun (acc : Nat × Nat × Nat × Nat × Nat × List Row) (le : String × Ent) =>
    let (i, raw, fr, cp, q, rows) := acc
    let e := le.2
    let ks := Ent.kinds L17 e
    let row : Row := ⟨i, raw, fr, cp, q, itemStr e.item, kindsStr e, le.1⟩
    (i + 1, raw + V.bytesOf L17 [e.item], fr + 8 * ks.length, cp + 8 * ks.count 0,
      q + V.queriesOf L17 [e.item], row :: rows)) start
  r.2.2.2.2.2.reverse

def Row.md (r : Row) : String :=
  s!"| {r.idx} | {r.raw} | {r.front} | {r.compact} | {r.query} | {r.item} | {r.kinds} | {r.label} |"

def rows2 : List Row := rowsOf wire2

/-- Totals of the walk: entries, `|π|`, expanded-front bytes, compact stored bytes, chain queries. -/
def totals2 : Nat × Nat × Nat × Nat :=
  (wire2.length, hdrLen P17 + V.bytesOf L17 (itemsOf (ents wire2)), 8 * (frontKinds (ents wire2)).length,
    8 * storedW (ents wire2))

theorem totals2_eq : totals2.2.1 = piLenS stage2A ∧ totals2.2.2.2 = 8 * storedW stage2A := by
  decide +kernel


/-! ## The compact front's segment literal (`SmallCapsDense.frontSegs` for stage 2) and the moved constants -/

/-- Run-length segments of a kind list; a repeat word takes its source from `srcs` in order. -/
def segsAux : Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | _, [], _ => []
  | f + 1, k :: ks, srcs =>
    if k = 2 then (2, (srcs.headD (2, 0)).2) :: segsAux f ks srcs.tail
    else
      let n := (ks.takeWhile (· == k)).length + 1
      (k, n) :: segsAux f (ks.drop (n - 1)) srcs

def segsOf (ks : List Nat) (srcs : List (Nat × Nat)) : List (Nat × Nat) := segsAux ks.length ks srcs

def curRepeats : List (Nat × Nat) := Multiproof.SmallCaps.frontSegs.filter (·.1 == 2)

/-- **Stage 2's `frontSegs`**: A23's repeat (the last two repeat words of ALLCS) stays; the zerocheck's goes. -/
def segs2 : List (Nat × Nat) := segsOf (frontKinds stage2A) (curRepeats.drop 2)

theorem segs2_expand : expandSegs segs2 = frontKinds stage2A := by decide +kernel

/-- `wire2_items`, `wire2_front` and `lits2` decided at once (they share the schedule's evaluation; M-f1c). -/
theorem wire2_all : itemsOf (ents wire2) = itemsOf stage2A ∧ frontKinds (ents wire2) = frontKinds stage2A ∧
    (8 * storedW stage2A = 55080 ∧ 8 * storedW stage2A + ckLen = 55112 ∧
    8 * storedW stage2A + ckLen + streamResShort = 55508 ∧ packedOfShort stage2A = 147044 ∧ ckChainOf stage2A = 794 ∧
    fillLoOf stage2A = 2048 ∧ fillHiOf stage2A = 50656 ∧ tailLoOf stage2A = 61848 ∧ codedW stage2A = 739 ∧
    repeatW stage2A = 2 ∧ derivedW stage2A = 150 ∧ qSS stage2A * 3 / 2 ≤ 16384) := by
  decide +kernel

/-- **The constants the compact front's modules take at stage 2** (`SmallCapsDense`, `SmallCapsFill*`,
`SmallCapsCheckpoint*`, `TailAdvice`): stored bytes = `ckByte`, `streamByte = ckByte + 32`,
`shortFrontBytes = streamByte + 396` (`streamResShort`), `packedBytes`, `ckChain`, `fillLo`, `fillHi`, `tailLo`, the coded fields;
and the query bound `qS·3/2 ≤ qV = 16384`. -/
theorem lits2 : 8 * storedW stage2A = 55080 ∧ 8 * storedW stage2A + ckLen = 55112 ∧
    8 * storedW stage2A + ckLen + streamResShort = 55508 ∧ packedOfShort stage2A = 147044 ∧ ckChainOf stage2A = 794 ∧
    fillLoOf stage2A = 2048 ∧ fillHiOf stage2A = 50656 ∧ tailLoOf stage2A = 61848 ∧ codedW stage2A = 739 ∧
    repeatW stage2A = 2 ∧ derivedW stage2A = 150 ∧ qSS stage2A * 3 / 2 ≤ 16384 :=
  wire2_all.2.2

/-- The labelled wire is `stage2A` (items). -/
theorem wire2_items : itemsOf (ents wire2) = itemsOf stage2A := wire2_all.1

/-- The labelled wire is `stage2A` (compact-front kinds). -/
theorem wire2_front : frontKinds (ents wire2) = frontKinds stage2A := wire2_all.2.1

end Lvm6.Ride.Wire
