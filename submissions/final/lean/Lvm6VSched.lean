-- New for lvm6 (WP-V1, part 1): FORMAT6 v2.2 §5–§7 as data: the Merkle geometry of each opened level, the
-- schedule items, the fixed sub-schedules §6.1, §6.2, §6.3 (core), §6.5, §6.6, and their counts.
import RecursionFast.Contract.Relation

/-!
# The lvm6 schedule (FORMAT6 §5, §6) as data

* `Lev`: one opened level (FORMAT6 §5): `2^ht` positions, a cap of `2^lv` nodes, rows of `wd` words of
  which the leaf carries the last `oc` (level 0: 64 and 46, season 1's `padRow`; levels 1–4: 32 and 32,
  sixteen `E` values), `t` openings. Derived: positions per draw `⌊128/ht⌋` (`per`), draws
  `⌈t/per⌉` (`draws`, at least one), path length `ht − lv` (`path`), leaf bytes `8·min oc wd` (`lb`),
  and the positions each draw contributes (`cnts`).
* `Item`: FORMAT6 §6's items. `E k` reads `k` scalars (16 B each), `K k` reads `k` words (8 B each),
  `cap i` reads level `i`'s cap (absorbed), `G g` is a ground group (an 8-B nonce, one draw, `g` bits of
  proof of work), `D k` is `k` further draws, `B` is a bind (a draw whose value is ignored, v2.2), `pos i g` is the ground group whose draws give level `i`'s
  positions (`G(g)`, `D(draws − 1)`), `open i` opens level `i` at the positions last drawn.
* The fixed parts: `s61`, `s62` (frozen subject to TOY2), `s63core`, `s65`, `s66`; `sched18 mid` puts the
  sub-schedules FORMAT6 §T still owes (`mid`: the sponge caller, §6.3's core, the link, the typed phases,
  the mini-bus) between §6.2 and §6.5.
* Counts (`bytesOf`, `queriesOf`, `noncesOf`) and the chain-query lengths (`fsLens`), with FORMAT6's
  table checked by `decide` (`counts_*`; `levs18`, `sched18` and the counts are (in `Lvm6P18Park` since INT11)) and the length rule (`fsLenOK`).
-/

namespace Lvm6.V

/-- One opened level of the commitment (FORMAT6 §5). -/
structure Lev where
  /-- `2^ht` positions. -/
  ht : Nat
  /-- The cap is `2^lv` nodes. -/
  lv : Nat
  /-- Words of a row as the verifier holds it. -/
  wd : Nat
  /-- Words the leaf carries (the row's last `oc`; the others read as zero). -/
  oc : Nat
  /-- Openings. -/
  t : Nat
deriving Inhabited, DecidableEq, Repr

namespace Lev

/-- Positions per draw: `⌊128/ht⌋`. -/
def per (l : Lev) : Nat := 128 / l.ht

/-- Draws for the positions: `⌈t/per⌉`, at least one (the ground draw). -/
def draws (l : Lev) : Nat := max 1 ((l.t + l.per - 1) / l.per)

/-- Siblings per opening. -/
def path (l : Lev) : Nat := l.ht - l.lv

/-- Bytes of a leaf. -/
def lb (l : Lev) : Nat := 8 * min l.oc l.wd

/-- The positions draw `j` contributes (the surplus of the last draw is dropped). -/
def cnts (l : Lev) : List Nat := (List.range l.draws).map fun j => min l.per (l.t - j * l.per)

end Lev

/-- One item of the schedule (FORMAT6 §6). -/
inductive Item
  /-- `k` `E` scalars, read and absorbed. -/
  | E (k : Nat)
  /-- `k` `K` words, read and absorbed. -/
  | K (k : Nat)
  /-- Level `i`'s cap, read and absorbed. -/
  | cap (i : Nat)
  /-- A ground group: the nonce, one draw, `g` bits of proof of work. -/
  | G (g : Nat)
  /-- `k` further draws (empty buffer). -/
  | D (k : Nat)
  /-- A bind (FORMAT6 v2.2 §4): one draw whose value and proof-of-work lane are ignored. -/
  | B
  /-- Level `i`'s positions: the ground group `G(g)`, then `D(draws − 1)`. -/
  | pos (i g : Nat)
  /-- Level `i`'s openings at the positions last drawn (not absorbed). -/
  | «open» (i : Nat)
deriving Inhabited, DecidableEq, Repr

/-! ## The fixed sub-schedules -/

/-- `m` copies of `xs`. -/
def rep (m : Nat) (xs : List Item) : List Item := (List.replicate m xs).flatten

/-! ## Commitment shapes: the cap level and the occupied words of a `(height, width)` -/

/-- The level with this height and width. -/
def levOf (L : List Lev) (ht w : Nat) : Option Lev := L.find? fun l => l.ht == ht && l.wd == w

/-- The cap level of a commitment of `2^ht` rows of `w` words. -/
def capOfL (L : List Lev) (ht w : Nat) : Nat := ((levOf L ht w).map Lev.lv).getD 0

/-- The occupied words of a commitment of `2^ht` rows of `w` words. -/
def occL (L : List Lev) (ht w : Nat) : Nat := ((levOf L ht w).map Lev.oc).getD w

/-! ## Read widths (FORMAT6 §1: 16 bytes an `E` scalar, 8 bytes a `K` word or a nonce) -/

/-- The widths of the reads an item makes, in order. -/
def widthsI : Item → List Nat
  | .E k => (List.replicate k [16]).flatten
  | .K k => (List.replicate k [8]).flatten
  | .G _ => [8]
  | .pos _ _ => [8]
  | _ => []

/-- The widths of the reads of a schedule, in order. -/
def widths : List Item → List Nat
  | [] => []
  | it :: r => widthsI it ++ widths r

/-- **The width of the `n`-th read** of a schedule (8 past its end). -/
def rwOf (s : List Item) (n : Nat) : Nat := (widths s).getD n 8

theorem mem_widths {s : List Item} {x : Nat} (h : x ∈ widths s) : x = 8 ∨ x = 16 := by
  induction s with
  | nil => simp [widths] at h
  | cons it r ih =>
    simp only [widths, List.mem_append] at h
    rcases h with h | h
    · cases it <;> simp [widthsI] at h <;> omega
    · exact ih h

theorem rwOf_pos (s : List Item) (n : Nat) : 0 < rwOf s n := by
  unfold rwOf
  rw [List.getD_eq_getElem?_getD]
  cases h : (widths s)[n]? with
  | none => simp
  | some x =>
    have := mem_widths (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega

/-! ## Counts -/

section Counts
variable (L : List Lev)

/-- Oracle queries an item asks. -/
def queriesI : Item → Nat
  | .E _ => 0
  | .K _ => 0
  | .cap _ => 0
  | .G _ => 1
  | .D k => k
  | .B => 1
  | .pos i _ => (L.getD i default).draws
  | .open i => (L.getD i default).t * (1 + (L.getD i default).path)

/-- Queries of a schedule. -/
def queriesOf (s : List Item) : Nat := (s.map (queriesI L)).sum
end Counts

end Lvm6.V
