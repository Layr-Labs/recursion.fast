-- Shape B sponge phase (`M = 22`, `κ_s = 13`, `D = 3, S = 8` unpacked multi-segment GKR with `b1-mid`,
-- two-half link `hh = 12, xl = 10` with `b1-link`, clean power-of-2 `placeB` offsets).
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place
import Lvm6KMultiSpongeB
import Lvm6DupB

/-!
# The shape-B sponge phase (`M = 22`, `κ_s = 13`, `D = 3, S = 8`)

Placements (`Lvm6Q2Place.placeB`):
* `SP`: half-slots `0..24` (`200·2^13` words from `0`, selector `0` on 1 bit)
* `Y`: sub-slots `200..224` of `2^13` words (`x + 2^13·(200 + l)`) on the rows `x % 4096 ≥ 2873` of each half;
  on the other rows `Y` is virtual (`y1`, `yOfB`): the next row's input state plus its message word
* `X`: blocks `928..944` of `2^11` words (`i + 2^11·(928 + l)`, `i = i' + 1024·t`, `29·2^16 = 928·2^11`)
* `STREAM`: child `t`'s half-slot `streamSlotB t = 30 + t` (`17x + l + 2^16·(30 + t)`, `x < 3072`)

* `SGoodB q`: `KBB.RegionValidB 13` and `OutRel 13 25` on `SP`/`Y`, `SpongeLink 13 contRowsB` with `msgH 12 10`.
* `spSB o kc`: the input end's bit claim at `(pt, bits 0 on 1)` and claims `cOutB`, `cLinkB` at 22 variables.
* **`claims_of_holdsB`**, **`bodySpecB`**, **`spongeBodyB_follows`**, **`spongeBodyB_noCommit`**.
-/

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the relation -/

/-- Stream half-slot of child `t` (`30` for copy A, `31` for copy B, each `2^16` words). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 30 else 31

/-- `SP` (`200·2^13` words from `0`, inside `[0, 2^21)`). -/
def spOfB (q : Stack) (x : ℕ) : K := q x

/-- Child `t`'s stream word `17x + l` (half-slot `streamSlotB t` of `2^16` words). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 16 * streamSlotB t)

/-- `Y`'s lane `l` at row `x`. `y1`: on the rows `x % 4096 < 2873` of each half (the next row continues the trace
hash) `Y` is virtual: the next row's input state plus its message word, both committed already. On the other rows it
is the stored cell (sub-slot `200 + l` of `2^13` words). -/
def yOfB (q : Stack) (l x : ℕ) : K :=
  if x % 4096 < 2873 then
    q (x + 1 + 2 ^ 13 * l) + (if l < 17 then mOfB q (x / 4096) (x % 4096 + 1) l else 0)
  else q (x + 2 ^ 13 * (200 + l))

/-- `X(i, l)` (blocks `928 + l` of `2^11` words, from `29·2^16 = 928·2^11`). -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (928 + l))

/-- The continuation rows of both halves (`rowsH 12 contRows6`). -/
def contRowsB : List ℕ := rowsH 12 contRows6

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 13 := by
  intro i hi
  simp only [contRowsB, rowsH, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRows6_bounds i h; omega
  · have := contRows6_bounds r hr; omega

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB rowsH
  refine List.nodup_append.2 ⟨contRows6_nodup, contRows6_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRows6_bounds a ha
  have h2 := contRows6_bounds r hr
  omega

/-- The two-half sponge link on the stack (`h = 13`, halves of `2^12` rows, split `3072`). -/
def LinkRelB (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 13 contRowsB (spOfB q) (fun i l ↦ yOfB q l i) (msgH 12 10 (mOfB q) (xOfB q))

/-- **The sponge relation of a shape-B stack.** -/
def SGoodB (q : Stack) : Prop :=
  KBB.RegionValidB 13 (spOfB q) ∧ Lvm.KG.OutRel 13 25 (spOfB q) (yOfB q) ∧ LinkRelB q

/-! ## `y1`: the rows whose `Y` is virtual, and the others -/

/-- The rows `x + 1` (13 bits, both halves) whose predecessor's `Y` is virtual (`x % 4096 < 2873`). -/
def yVirtRows : List ℕ := List.range' 1 2873 ++ List.range' 4097 2873

/-- The other continuation rows: their predecessor's `Y` is stored (`contRowsB` minus `yVirtRows`). -/
def yStoreRows : List ℕ :=
  List.range' 2874 12 ++ (List.range' 3472 31 ++ (List.range' 3937 31 ++
    (List.range' 6970 12 ++ (List.range' 7568 31 ++ List.range' 8033 31))))

theorem mem_yVirtRows {i : ℕ} : i ∈ yVirtRows ↔ (1 ≤ i ∧ i ≤ 2873) ∨ (4097 ≤ i ∧ i ≤ 6969) := by
  simp only [yVirtRows, List.mem_append, List.mem_range'_1]
  omega

theorem mem_yStoreRows {i : ℕ} : i ∈ yStoreRows ↔ (2874 ≤ i ∧ i < 2886) ∨ (3472 ≤ i ∧ i < 3503) ∨
    (3937 ≤ i ∧ i < 3968) ∨ (6970 ≤ i ∧ i < 6982) ∨ (7568 ≤ i ∧ i < 7599) ∨ (8033 ≤ i ∧ i < 8064) := by
  simp only [yStoreRows, List.mem_append, List.mem_range'_1]

theorem mem_contRows6 {i : ℕ} : i ∈ contRows6 ↔ (1 ≤ i ∧ i < 2886) ∨ (3472 ≤ i ∧ i < 3503) ∨
    (3937 ≤ i ∧ i < 3968) := by
  simp only [contRows6, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨i - 1, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨i - 3472, by omega, by omega⟩)
    · exact Or.inr ⟨i - 3937, by omega, by omega⟩

theorem mem_contRowsB {i : ℕ} : i ∈ contRowsB ↔ (1 ≤ i ∧ i < 2886) ∨ (3472 ≤ i ∧ i < 3503) ∨
    (3937 ≤ i ∧ i < 3968) ∨ (4097 ≤ i ∧ i < 6982) ∨ (7568 ≤ i ∧ i < 7599) ∨ (8033 ≤ i ∧ i < 8064) := by
  simp only [contRowsB, rowsH, List.mem_append, List.mem_map, mem_contRows6]
  constructor
  · rintro (h | ⟨a, h, rfl⟩) <;> omega
  · intro h
    by_cases h4 : i < 4096
    · exact Or.inl (by omega)
    · exact Or.inr ⟨i - 4096, by omega, by omega⟩

theorem yVirtRows_nodup : yVirtRows.Nodup := by
  unfold yVirtRows
  refine List.nodup_append.2 ⟨List.nodup_range', List.nodup_range', ?_⟩
  intro a ha b hb
  rw [List.mem_range'_1] at ha hb
  omega

theorem yVirtRows_bounds : ∀ i ∈ yVirtRows, 1 ≤ i ∧ i < 2 ^ 13 := fun i hi ↦ by
  have := mem_yVirtRows.1 hi
  omega

theorem yStoreRows_nodup : yStoreRows.Nodup := by
  unfold yStoreRows
  refine List.nodup_append.2 ⟨List.nodup_range', List.nodup_append.2 ⟨List.nodup_range',
    List.nodup_append.2 ⟨List.nodup_range', List.nodup_append.2 ⟨List.nodup_range',
      List.nodup_append.2 ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals
    intro a ha b hb
    simp only [List.mem_append, List.mem_range'_1] at ha hb
    omega

theorem yStoreRows_bounds : ∀ i ∈ yStoreRows, 1 ≤ i ∧ i < 2 ^ 13 := fun i hi ↦ by
  have := mem_yStoreRows.1 hi
  omega

/-! ## The program and its output -/

/-- The start group's lane weight `eq(r_x, l % 5)·eq(r_y, l / 5)` (`rxy = r_x ‖ r_y`, three coordinates each). -/
def lwB (rxy : List E2) (l : ℕ) : E2 := eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5)

/-- The 13-coordinate point of the aligned block of `2^low` rows at prefix `pfx`: `a_{<low} ‖ bits(pfx, 13 - low)`.
Its claim is scaled by `eqAtF (a.drop low) pfx`. -/
def blkPt (a : List E2) (pfx low : ℕ) : List E2 := a.take low ++ bitsF pfx (13 - low)

/-- The committed middle states and every row of the stored `Y` cells (`25(m+1)+l`, `m < 8, l < 25`), selector 0 on
the 9 bits above `r` (`13 + 9 = 22`), weighted by `(r_seg, r_x, r_y)`: claim 2's weight before `y1`. -/
def wMidB (r sl : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range 8 ×ˢ range 25, eqAtF (sl.take 3) i.1 * lwB (sl.drop 3) i.2 *
    eqPt (r ++ bitsF (25 * (i.1 + 1) + i.2) 9) pt

/-- `Σ_{l<25} lw(l)·eq(p ‖ bits(base + l, 9), ·)`: the 25 lanes from sub-slot `base` at the row point `p`. -/
def wLaneB (rxy p : List E2) (base : ℕ) (pt : List E2) : E2 :=
  ∑ l ∈ range 25, lwB rxy l * eqPt (p ++ bitsF (base + l) 9) pt

/-- `y1`: the next row's input state (`SP` slot `l`, row `k + 1`) for the rows `k` whose `Y` is virtual. -/
def wNextB (r sl : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 13) ×ˢ range 25, (if i.1 + 1 ∈ yVirtRows then eqAtF r i.1 else 0) * lwB (sl.drop 3) i.2 *
    eqPt (bitsF (i.1 + 1) 13 ++ bitsF i.2 9) pt

/-- `y1`: the next row's message word (stream word `17(k + 1) + l` of the half) for the virtual rows `k < 2873`. -/
def wMsgB (r sl : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 2873), lwB (sl.drop 3) i.1 *
      (eqAtF [r.getD 12 0] i.2.1 * eqAtF (r.take 12) i.2.2) *
    eqPt (bitsF (17 * (i.2.2 + 1) + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt

/-- Claim 2 (unified `c_tot`): committed middle states + output `Y`, weighted by `(r_seg, r_x, r_y)`. `y1`: `Y` is
`yOfB`: `wMidB` carries the stored cell of every row; the second term removes it (characteristic 2) and puts the
stored rows back (blocks `[2873, 3072)` and `[3072, 4096)` of each half); `wNextB` and `wMsgB` are the virtual rows. -/
def cOutB (o : KBB.SpOutB) : StackClaim6 :=
  (fun pt ↦ wMidB o.1 o.2.2.1.sl pt +
      eqAtF (o.2.2.1.sl.take 3) 7 * (wLaneB (o.2.2.1.sl.drop 3) o.1 200 pt +
        ∑ t ∈ range 2,
          ((eqAtF (o.1.drop 0) (4096 * t + 2873) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (4096 * t + 2873) 0) 200 pt +
            eqAtF (o.1.drop 1) (2048 * t + 1437) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (2048 * t + 1437) 1) 200 pt +
            eqAtF (o.1.drop 2) (1024 * t + 719) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (1024 * t + 719) 2) 200 pt +
            eqAtF (o.1.drop 6) (64 * t + 45) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (64 * t + 45) 6) 200 pt +
            eqAtF (o.1.drop 7) (32 * t + 23) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (32 * t + 23) 7) 200 pt) +
          eqAtF (o.1.drop 10) (3 + 4 * t) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (3 + 4 * t) 10) 200 pt)) +
      eqAtF (o.2.2.1.sl.take 3) 7 * wNextB o.1 o.2.2.1.sl pt +
      eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt,
    o.2.2.1.cout)

/-- `b1-link`: the link's coordinates `ρ ‖ λ` (`13 + 5 = 18` coords) as a `LinkOut`. -/
def lkOfB (kc : List E2) : LinkOut := (kc, (kc.take 13, 0), [])

/-- Link `in` at `ρ` (`SP` lane `l`: sub-slot `l` of `2^13` words on 9 bits, `13 + 9 = 22`). -/
def cInB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 13) l * eqPt (lk.2.1.1 ++ bitsF l 9) pt, lk.2.2.getD 1 0)

/-- Link `M`: `Σ_l ω_l Σ_t eq(ρ_12, t) Σ_{x<3072} eq(ρ_{<12}, x)·M_t(x, l)` at the stream words on 22 bits. -/
def cMB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 3072), eqAtF (lk.1.drop 13) i.1 *
      (eqAtF [lk.2.1.1.getD 12 0] i.2.1 * eqAtF (lk.2.1.1.take 12) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt,
    lk.2.2.getD 2 0)

/-- Link `X`: `Σ_l ω_l X̃_l(ρ_{<10} ‖ ρ_12)` (block `928 + l` of `2^11` words on 11 bits, `11 + 11 = 22`). -/
def cXB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 13) l *
      eqPt (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 12 0] ++ bitsF (928 + l) 11) pt,
    lk.2.2.getD 3 0)

/-- Link `Y` shifted, on the stored rows only (`y1`): `Σ_{k, l} Sc(ρ, k)·ω_l·Y_l(k)` over `yStoreRows`
(sub-slot `200 + l` of `2^13` words on 9 bits, `13 + 9 = 22`). -/
def wYB (kc : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF yStoreRows (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2 *
    eqPt (bitsF i.1 13 ++ bitsF (200 + i.2) 9) pt

/-- The eight aligned blocks `(pfx, low)` of the rows whose link is still tested (`{0}`, `[2873, 3072)`, `{2873}`,
`[3072, 4096)` of each half; `{2873}` cancels the first row of `[2873, 3072)` in characteristic 2). -/
def linkBlocks : List (ℕ × ℕ) :=
  [(0, 0),
   (2873, 0), (1437, 1), (719, 2), (45, 6), (23, 7),
   (2873, 0), (3, 10),
   (4096, 0),
   (6969, 0), (3485, 1), (1743, 2), (109, 6), (55, 7),
   (6969, 0), (7, 10)]

/-- A lane sum `Σ_{l<n} eq(λ, l)·eq(p ‖ bits(base + l, w), ·)`. -/
def wLaneSB (lam p : List E2) (base n w : ℕ) (pt : List E2) : E2 :=
  ∑ l ∈ range n, eqAtF lam l * eqPt (p ++ bitsF (base + l) w) pt

/-- `y1`: the link's `in` on the tested rows (the others cancel against the virtual `Y`). -/
def wInB (kc : List E2) (pt : List E2) : E2 :=
  (linkBlocks.map fun b ↦ eqAtF ((kc.take 13).drop b.2) b.1 *
    wLaneSB (kc.drop 13) (blkPt (kc.take 13) b.1 b.2) 0 25 9 pt).sum

/-- Link `M` on the rows `x < X` of both halves. -/
def wMXB (kc : List E2) (X : ℕ) (pt : List E2) : E2 :=
  ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range X), eqAtF (kc.drop 13) i.1 *
      (eqAtF [(kc.take 13).getD 12 0] i.2.1 * eqAtF ((kc.take 13).take 12) i.2.2) *
    eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt

/-- **Claim 4 (`b1-link`, `y1`)**: the link's zero test at `(ρ, λ)` as one stack claim of value 0 (`KsH.LinkSumB`
with `Y = yOfB`): the stored `Y` shifted, `in` on the tested rows, `M` on the rows `{0} ∪ [2874, 3072)` (as
`[0, 3072) + [0, 2874) + [0, 1)`), `X`. -/
def cLinkB (kc : List E2) : StackClaim6 :=
  (fun pt ↦ wYB kc pt + wInB kc pt + (wMXB kc 3072 pt + wMXB kc 2874 pt + wMXB kc 1 pt) +
      selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt, 0)

/-- What the shape-B sponge phase returns (`rf6`): the input end's bit-linear claim (to the Frobenius switch) and
its stack claims. -/
structure SpOutD where
  /-- The input end's bit-linear claim at `(pt, bits 0 on 1)` (`21 + 1 = 22` coordinates), weights `ω`. -/
  bit : BitClaim
  /-- The column claims on the stack. -/
  claims : List StackClaim6

/-- The sponge phase's claims hold of a stack. -/
def SpOutD.Holds (μ : ℕ) (o : SpOutD) (q : Stack) : Prop :=
  o.bit.Holds μ q ∧ ∀ c ∈ o.claims, c.Holds μ q

/-- **The shape-B sponge output**: the bit claim at `(pt, bits 0 on 1)` (`21 + 1 = 22` coords) and claims `cOutB`,
`cLinkB`. -/
def spSB (o : KBB.SpOutB) (kc : List E2) : SpOutD :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.om, o.2.2.2.v⟩,
    cOutB o :: [cLinkB kc]⟩

/-- **The shape-B sponge body**: multi-segment caller and core at `h = 13`, two-half link (`hh = 12`). -/
def spongeBodyB : VerifierProgram SpOutD :=
  KBB.spCaller6Multi 13 >>= fun o ↦ ksLinkProgB 12 >>= fun kc ↦ pure (spSB o kc)

/-! ## `d2`: the claims on the committed stack (the relation is on the logical stack `Dup.dupS q`) -/

/-- **The sponge relation of a committed shape-B stack** (`d2`): `SGoodB` of the logical stack. -/
def SGoodD (q : Stack) : Prop := SGoodB (Dup.dupS q)

/-- Claim 2's weight on `SP` and `Y` cells (`cOutB` without the message term). -/
def cOutP (o : KBB.SpOutB) (pt : List E2) : E2 :=
  wMidB o.1 o.2.2.1.sl pt +
    eqAtF (o.2.2.1.sl.take 3) 7 * (wLaneB (o.2.2.1.sl.drop 3) o.1 200 pt +
      ∑ t ∈ range 2,
        ((eqAtF (o.1.drop 0) (4096 * t + 2873) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (4096 * t + 2873) 0) 200 pt +
          eqAtF (o.1.drop 1) (2048 * t + 1437) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (2048 * t + 1437) 1) 200 pt +
          eqAtF (o.1.drop 2) (1024 * t + 719) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (1024 * t + 719) 2) 200 pt +
          eqAtF (o.1.drop 6) (64 * t + 45) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (64 * t + 45) 6) 200 pt +
          eqAtF (o.1.drop 7) (32 * t + 23) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (32 * t + 23) 7) 200 pt) +
        eqAtF (o.1.drop 10) (3 + 4 * t) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (3 + 4 * t) 10) 200 pt)) +
    eqAtF (o.2.2.1.sl.take 3) 7 * wNextB o.1 o.2.2.1.sl pt

/-- **Claim 2 on the committed stack** (`d2`): `cOutB`'s `SP`/`Y` weight pushed, its message term as it is. For an
output whose point `o.1` has 13 coordinates it holds of `q` iff `cOutB o` holds of `Dup.dupS q` (`holds_cOutD`). -/
def cOutD (o : KBB.SpOutB) : StackClaim6 :=
  (fun pt ↦ Dup.pushW (cOutP o) pt + eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt, o.2.2.1.cout)

/-- Claim 4's weight on `SP` and `Y` cells (the stored `Y` shifted and `in` on the tested rows). -/
def cLinkP (kc : List E2) (pt : List E2) : E2 := wYB kc pt + wInB kc pt

/-- **Claim 4 on the committed stack** (`d2`): `cLinkB`'s `SP`/`Y` weight pushed, its `M` and `X` terms as they are.
For coordinates `kc` whose first part `kc.take 13` has 13 entries it holds of `q` iff `cLinkB kc` holds of
`Dup.dupS q` (`holds_cLinkD`). -/
def cLinkD (kc : List E2) : StackClaim6 :=
  (fun pt ↦ Dup.pushW (cLinkP kc) pt + (wMXB kc 3072 pt + wMXB kc 2874 pt + wMXB kc 1 pt) +
      selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt, 0)

/-- **The shape-B sponge output on the committed stack** (`d2`): `spSB`'s bit claim (a claim on the logical
stack) and the pushed claims. -/
def spSD (o : KBB.SpOutB) (kc : List E2) : SpOutD :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.om, o.2.2.2.v⟩,
    cOutD o :: [cLinkD kc]⟩

/-- **The shape-B sponge body** (`d2`): `spongeBodyB` with the claims on the committed stack. -/
def spongeBodyD : VerifierProgram SpOutD :=
  KBB.spCaller6Multi 13 >>= fun o ↦ ksLinkProgB 12 >>= fun kc ↦ pure (spSD o kc)

/-- **The sponge output holds of a committed stack** (`d2`): the bit claim of the logical stack, the claims of the
committed one. -/
def HoldsD (o : SpOutD) (q : Stack) : Prop :=
  o.bit.Holds 22 (Dup.dupS q) ∧ ∀ c ∈ o.claims, c.Holds 22 q

/-! ## The claims -/

/-- A sum of point weights' value (`sum_holds` as an equation). -/
theorem sum_val {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x) =
      ∑ i ∈ s, a i * stepMleK m (p i) q :=
  (sum_holds s a p hp (q := q)
    (v := ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x))
    (by unfold StackClaim6.Holds; rfl)).symm

/-- A weight against a stack on the cube of 22 variables. -/
noncomputable def dotS (W : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (q x)

theorem dotS_add (A B : List E2 → E2) (q : Stack) :
    dotS (fun pt ↦ A pt + B pt) q = dotS A q + dotS B q := by
  unfold dotS
  simp only [add_mul, Finset.sum_add_distrib]

theorem dotS_smul (c : E2) (A : List E2 → E2) (q : Stack) : dotS (fun pt ↦ c * A pt) q = c * dotS A q := by
  unfold dotS
  simp only [mul_assoc, ← Finset.mul_sum]

theorem dotS_sum {ι : Type} (s : Finset ι) (F : ι → List E2 → E2) (q : Stack) :
    dotS (fun pt ↦ ∑ i ∈ s, F i pt) q = ∑ i ∈ s, dotS (F i) q := by
  unfold dotS
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem dotS_listSum {α : Type} (L : List α) (F : α → List E2 → E2) (q : Stack) :
    dotS (fun pt ↦ (L.map fun b ↦ F b pt).sum) q = (L.map fun b ↦ dotS (F b) q).sum := by
  induction L with
  | nil => simp [dotS]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dotS_add, ih]

theorem dotS_pts {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = 22) (q : Stack) :
    dotS (fun pt ↦ ∑ i ∈ s, a i * eqPt (p i) pt) q = ∑ i ∈ s, a i * stepMleK 22 (p i) q :=
  sum_val s a p hp q

/-! ### Sums over the rows of the two halves -/

theorem sum_two (g : ℕ → E2) : ∑ t ∈ range 2, g t = g 0 + g 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem sum_halves (F : ℕ → E2) :
    ∑ k ∈ range (2 ^ 13), F k = ∑ t ∈ range 2, ∑ j ∈ range 4096, F (4096 * t + j) := by
  have e := Finset.sum_range_add F 4096 4096
  simp only [Nat.reduceAdd] at e
  rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, e, sum_two]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem sum_rows12 (G : ℕ → E2) : ∑ j ∈ range 4096, G j =
    ∑ x ∈ range 2873, G x + ∑ x ∈ range 199, G (2873 + x) + ∑ x ∈ range 1024, G (3072 + x) := by
  have e1 := Finset.sum_range_add G 3072 1024
  have e2 := Finset.sum_range_add G 2873 199
  simp only [Nat.reduceAdd] at e1 e2
  rw [e1, e2]

theorem sum_199 (G : ℕ → E2) : ∑ x ∈ range 199, G (2873 + x) =
    G 2873 + ∑ x ∈ range 2, G (2874 + x) + ∑ x ∈ range 4, G (2876 + x) +
      ∑ x ∈ range 64, G (2880 + x) + ∑ x ∈ range 128, G (2944 + x) := by
  have h1 := Finset.sum_range_add (fun x ↦ G (2873 + x)) 71 128
  have h2 := Finset.sum_range_add (fun x ↦ G (2873 + x)) 7 64
  have h3 := Finset.sum_range_add (fun x ↦ G (2873 + x)) 3 4
  have h4 := Finset.sum_range_add (fun x ↦ G (2873 + x)) 1 2
  simp only [Nat.reduceAdd, Finset.sum_range_one] at h1 h2 h3 h4
  have c2 : ∑ x ∈ range 2, G (2873 + (1 + x)) = ∑ x ∈ range 2, G (2874 + x) :=
    Finset.sum_congr rfl fun x _ ↦ by congr 1; omega
  have c4 : ∑ x ∈ range 4, G (2873 + (3 + x)) = ∑ x ∈ range 4, G (2876 + x) :=
    Finset.sum_congr rfl fun x _ ↦ by congr 1; omega
  have c64 : ∑ x ∈ range 64, G (2873 + (7 + x)) = ∑ x ∈ range 64, G (2880 + x) :=
    Finset.sum_congr rfl fun x _ ↦ by congr 1; omega
  have c128 : ∑ x ∈ range 128, G (2873 + (71 + x)) = ∑ x ∈ range 128, G (2944 + x) :=
    Finset.sum_congr rfl fun x _ ↦ by congr 1; omega
  rw [h1, h2, h3, h4, c2, c4, c64, c128]

theorem tele2 (f : ℕ → E2) : ∀ n, ∑ x ∈ range n, f (x + 1) + ∑ x ∈ range n, f x = f 0 + f n
  | 0 => by simp [CharTwo.add_self_eq_zero]
  | n + 1 => by
    have ih := tele2 f n
    have h2 : f n + f n = 0 := CharTwo.add_self_eq_zero _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih + h2

theorem shift1 (m : ℕ → E2) (n : ℕ) :
    ∑ x ∈ range n, m (x + 1) = ∑ x ∈ range (n + 1), m x + ∑ x ∈ range 1, m x := by
  have h2 : m 0 + m 0 = 0 := CharTwo.add_self_eq_zero _
  rw [Finset.sum_range_succ', Finset.sum_range_one]
  linear_combination -h2

theorem sum_lt17 (f : ℕ → E2) : ∑ l ∈ range 25, (if l < 17 then f l else 0) = ∑ l ∈ range 17, f l := by
  have e := Finset.sum_range_add (fun l ↦ if l < 17 then f l else 0) 17 8
  simp only [Nat.reduceAdd] at e
  rw [e, Finset.sum_eq_zero (s := range 8), add_zero]
  · exact Finset.sum_congr rfl fun l hl ↦ if_pos (Finset.mem_range.1 hl)
  · intro x _
    exact if_neg (by omega)

theorem sum_virt (X : ℕ → E2) :
    ∑ k ∈ range (2 ^ 13), (if k + 1 ∈ yVirtRows then X k else 0) =
      ∑ t ∈ range 2, ∑ j ∈ range 2873, X (4096 * t + j) := by
  rw [sum_halves]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [sum_rows12, Finset.sum_eq_zero (s := range 199), Finset.sum_eq_zero (s := range 1024), add_zero, add_zero]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [if_pos (mem_yVirtRows.2 (by omega))]
  · intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [if_neg (fun h ↦ by have := mem_yVirtRows.1 h; omega)]
  · intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [if_neg (fun h ↦ by have := mem_yVirtRows.1 h; omega)]

/-- The virtual rows' `S0` cells against `in` (`H` = the weighted cell of a row): what is left is `in` on the
tested rows. -/
theorem tele_link (H : ℕ → E2) :
    ∑ k ∈ range (2 ^ 13), (if k + 1 ∈ yVirtRows then H (k + 1) else 0) + ∑ k ∈ range (2 ^ 13), H k =
      ∑ t ∈ range 2, (H (4096 * t) + ∑ x ∈ range 199, H (4096 * t + (2873 + x)) + H (4096 * t + 2873) +
        ∑ x ∈ range 1024, H (4096 * t + (3072 + x))) := by
  rw [sum_virt (fun k ↦ H (k + 1)), sum_halves H, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sum_rows12]
  have e := tele2 (fun j ↦ H (4096 * t + j)) 2873
  simp only [Nat.add_zero, ← Nat.add_assoc] at e
  linear_combination e

theorem linkBlocks_sum (g : ℕ × ℕ → E2) : (linkBlocks.map g).sum =
    ∑ t ∈ range 2, (g (4096 * t, 0) +
      (g (4096 * t + 2873, 0) + g (2048 * t + 1437, 1) + g (1024 * t + 719, 2) +
        g (64 * t + 45, 6) + g (32 * t + 23, 7)) +
      g (4096 * t + 2873, 0) + g (3 + 4 * t, 10)) := by
  rw [sum_two]
  simp only [linkBlocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceMul, Nat.reduceAdd]
  ring

/-! ### Aligned blocks of rows -/

theorem eqAtF_blk {h : ℕ} (a : List E2) (hh : h ≤ a.length) (pfx x : ℕ) (hx : x < 2 ^ h) :
    eqAtF a (2 ^ h * pfx + x) = eqAtF (a.take h) x * eqAtF (a.drop h) pfx := by
  have htl : (a.take h).length = h := by rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop h a]
  rw [eqAtF_append, htl, eqAtF_mod (a.take h), htl,
    show (2 ^ h * pfx + x) % 2 ^ h = x by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx],
    show (2 ^ h * pfx + x) / 2 ^ h = pfx by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hx, Nat.zero_add]]

theorem drop12 (a : List E2) (ha : a.length = 13) : a.drop 12 = [a.getD 12 0] := by
  have h12 : 12 < a.length := by omega
  rw [List.drop_eq_getElem_cons h12, List.drop_eq_nil_of_le (by omega), List.getD_eq_getElem _ _ h12]

theorem eqAtF_half (a : List E2) (ha : a.length = 13) (t j : ℕ) (hj : j < 4096) :
    eqAtF a (4096 * t + j) = eqAtF (a.take 12) j * eqAtF [a.getD 12 0] t := by
  have e := eqAtF_blk (h := 12) a (by omega) t j (by norm_num; exact hj)
  rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, drop12 a ha] at e
  exact e

theorem blk_sum {h k : ℕ} (a : List E2) (ha : a.length = h + k) {pfx : ℕ} (hp : pfx < 2 ^ k) (f : ℕ → K) :
    eqAtF (a.drop h) pfx * stepMleK (h + k) (a.take h ++ bitsF pfx k) f =
      ∑ x ∈ range (2 ^ h), eqAtF a (2 ^ h * pfx + x) * kF (f (2 ^ h * pfx + x)) := by
  unfold stepMleK
  rw [sum_block (by rw [List.length_take]; omega) hp (fun n ↦ kF (f n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [eqAtF_blk a (by omega) pfx x (Finset.mem_range.1 hx), Nat.add_comm x]
  ring

theorem blkPt_length (a : List E2) (ha : a.length = 13) (pfx : ℕ) {low : ℕ} (hl : low ≤ 13) :
    (blkPt a pfx low).length = 13 := by
  unfold blkPt
  rw [List.length_append, List.length_take, bitsF_length, ha]
  omega

theorem blk_sum13 (a : List E2) (ha : a.length = 13) (pfx low : ℕ) (hl : low ≤ 13) (hp : pfx < 2 ^ (13 - low))
    (f : ℕ → K) :
    eqAtF (a.drop low) pfx * stepMleK 13 (blkPt a pfx low) f =
      ∑ x ∈ range (2 ^ low), eqAtF a (2 ^ low * pfx + x) * kF (f (2 ^ low * pfx + x)) := by
  have e := blk_sum (h := low) (k := 13 - low) a (by omega) hp f
  have h13 : low + (13 - low) = 13 := by omega
  rw [h13] at e
  exact e

theorem blk0 (a : List E2) (ha : a.length = 13) {i : ℕ} (hi : i < 2 ^ 13) (f : ℕ → K) :
    eqAtF (a.drop 0) i * stepMleK 13 (blkPt a i 0) f = eqAtF a i * kF (f i) := by
  rw [blk_sum13 a ha i 0 (by omega) (by simpa using hi) f]
  simp

theorem blkA (a : List E2) (ha : a.length = 13) {t : ℕ} (ht : t < 2) (f : ℕ → K) :
    (eqAtF (a.drop 0) (4096 * t + 2873) * stepMleK 13 (blkPt a (4096 * t + 2873) 0) f +
     eqAtF (a.drop 1) (2048 * t + 1437) * stepMleK 13 (blkPt a (2048 * t + 1437) 1) f +
     eqAtF (a.drop 2) (1024 * t + 719) * stepMleK 13 (blkPt a (1024 * t + 719) 2) f +
     eqAtF (a.drop 6) (64 * t + 45) * stepMleK 13 (blkPt a (64 * t + 45) 6) f +
     eqAtF (a.drop 7) (32 * t + 23) * stepMleK 13 (blkPt a (32 * t + 23) 7) f) =
      ∑ x ∈ range 199, eqAtF a (4096 * t + (2873 + x)) * kF (f (4096 * t + (2873 + x))) := by
  rw [sum_199 (fun j ↦ eqAtF a (4096 * t + j) * kF (f (4096 * t + j)))]
  rw [blk_sum13 a ha (4096 * t + 2873) 0 (by omega) (by norm_num; omega) f,
      blk_sum13 a ha (2048 * t + 1437) 1 (by omega) (by norm_num; omega) f,
      blk_sum13 a ha (1024 * t + 719) 2 (by omega) (by norm_num; omega) f,
      blk_sum13 a ha (64 * t + 45) 6 (by omega) (by norm_num; omega) f,
      blk_sum13 a ha (32 * t + 23) 7 (by omega) (by norm_num; omega) f]
  simp only [pow_zero, Finset.sum_range_one, Nat.one_mul, Nat.add_zero,
             show (2 : ℕ) ^ 1 = 2 by norm_num, show (2 : ℕ) ^ 2 = 4 by norm_num,
             show (2 : ℕ) ^ 6 = 64 by norm_num, show (2 : ℕ) ^ 7 = 128 by norm_num]
  have h2 : ∑ x ∈ range 2, eqAtF a (2 * (2048 * t + 1437) + x) * kF (f (2 * (2048 * t + 1437) + x)) =
      ∑ x ∈ range 2, eqAtF a (4096 * t + (2874 + x)) * kF (f (4096 * t + (2874 + x))) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show 2 * (2048 * t + 1437) + x = 4096 * t + (2874 + x) by ring]
  have h4 : ∑ x ∈ range 4, eqAtF a (4 * (1024 * t + 719) + x) * kF (f (4 * (1024 * t + 719) + x)) =
      ∑ x ∈ range 4, eqAtF a (4096 * t + (2876 + x)) * kF (f (4096 * t + (2876 + x))) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show 4 * (1024 * t + 719) + x = 4096 * t + (2876 + x) by ring]
  have h64 : ∑ x ∈ range 64, eqAtF a (64 * (64 * t + 45) + x) * kF (f (64 * (64 * t + 45) + x)) =
      ∑ x ∈ range 64, eqAtF a (4096 * t + (2880 + x)) * kF (f (4096 * t + (2880 + x))) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show 64 * (64 * t + 45) + x = 4096 * t + (2880 + x) by ring]
  have h128 : ∑ x ∈ range 128, eqAtF a (128 * (32 * t + 23) + x) * kF (f (128 * (32 * t + 23) + x)) =
      ∑ x ∈ range 128, eqAtF a (4096 * t + (2944 + x)) * kF (f (4096 * t + (2944 + x))) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show 128 * (32 * t + 23) + x = 4096 * t + (2944 + x) by ring]
  rw [h2, h4, h64, h128]

theorem blkB (a : List E2) (ha : a.length = 13) {t : ℕ} (ht : t < 2) (f : ℕ → K) :
    eqAtF (a.drop 10) (3 + 4 * t) * stepMleK 13 (blkPt a (3 + 4 * t) 10) f =
      ∑ x ∈ range 1024, eqAtF a (4096 * t + (3072 + x)) * kF (f (4096 * t + (3072 + x))) := by
  rw [blk_sum13 a ha (3 + 4 * t) 10 (by omega) (by norm_num; omega) f, show (2 : ℕ) ^ 10 = 1024 by norm_num]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show 1024 * (3 + 4 * t) + x = 4096 * t + (3072 + x) by ring]

/-! ### `Y` row by row -/

theorem kF_yOfB (q : Stack) (l x : ℕ) : (kF (yOfB q l x) : E2) =
    if x % 4096 < 2873 then
      kF (q (x + 1 + 2 ^ 13 * l)) + (if l < 17 then kF (mOfB q (x / 4096) (x % 4096 + 1) l) else 0)
    else kF (q (x + 2 ^ 13 * (200 + l))) := by
  unfold yOfB
  split_ifs <;> simp

/-- The stored rows of lane `l`'s `Y` at a row point (blocks `[2873, 3072)` and `[3072, 4096)` of each half). -/
noncomputable def yStoreS (r : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ t ∈ range 2,
    ((eqAtF (r.drop 0) (4096 * t + 2873) * stepMleK 13 (blkPt r (4096 * t + 2873) 0) (fun x ↦ q (x + 2 ^ 13 * (200 + l))) +
      eqAtF (r.drop 1) (2048 * t + 1437) * stepMleK 13 (blkPt r (2048 * t + 1437) 1) (fun x ↦ q (x + 2 ^ 13 * (200 + l))) +
      eqAtF (r.drop 2) (1024 * t + 719) * stepMleK 13 (blkPt r (1024 * t + 719) 2) (fun x ↦ q (x + 2 ^ 13 * (200 + l))) +
      eqAtF (r.drop 6) (64 * t + 45) * stepMleK 13 (blkPt r (64 * t + 45) 6) (fun x ↦ q (x + 2 ^ 13 * (200 + l))) +
      eqAtF (r.drop 7) (32 * t + 23) * stepMleK 13 (blkPt r (32 * t + 23) 7) (fun x ↦ q (x + 2 ^ 13 * (200 + l)))) +
    eqAtF (r.drop 10) (3 + 4 * t) * stepMleK 13 (blkPt r (3 + 4 * t) 10) (fun x ↦ q (x + 2 ^ 13 * (200 + l))))

/-- The virtual rows of lane `l`'s `Y`: the next row's input state. -/
noncomputable def yNextS (r : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ k ∈ range (2 ^ 13), (if k + 1 ∈ yVirtRows then eqAtF r k else 0) * kF (q (k + 1 + 2 ^ 13 * l))

/-- The virtual rows of lane `l`'s `Y`: the next row's message word. -/
noncomputable def yMsgS (r : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ t ∈ range 2, eqAtF [r.getD 12 0] t * ∑ k ∈ range 2873, eqAtF (r.take 12) k * kF (mOfB q t (k + 1) l)

/-- **`Ỹ_l(r)` on the stack**: the stored rows, and on the virtual rows the next row's state and message. -/
theorem yMle (r : List E2) (hr : r.length = 13) (q : Stack) (l : ℕ) :
    stepMleK 13 r (yOfB q l) =
      yStoreS r q l + yNextS r q l + (if l < 17 then yMsgS r q l else 0) := by
  have hN : yNextS r q l = ∑ t ∈ range 2, ∑ j ∈ range 2873,
      eqAtF r (4096 * t + j) * kF (q (4096 * t + j + 1 + 2 ^ 13 * l)) := by
    unfold yNextS
    simp only [ite_mul, zero_mul]
    exact sum_virt (fun k ↦ eqAtF r k * kF (q (k + 1 + 2 ^ 13 * l)))
  have hM : (if l < 17 then yMsgS r q l else 0) = ∑ t ∈ range 2, ∑ j ∈ range 2873,
      eqAtF r (4096 * t + j) * (if l < 17 then kF (mOfB q t (j + 1) l) else 0) := by
    by_cases hl : l < 17
    · simp only [if_pos hl]
      unfold yMsgS
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [eqAtF_half r hr t j (by have := Finset.mem_range.1 hj; omega)]
      ring
    · simp only [if_neg hl, mul_zero, Finset.sum_const_zero]
  rw [hN, hM]
  unfold yStoreS
  conv_lhs => unfold stepMleK
  rw [sum_halves, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [sum_rows12, blkA r hr ht', blkB r hr ht']
  have p1 : ∑ x ∈ range 2873, eqAtF r (4096 * t + x) * kF (yOfB q l (4096 * t + x)) =
      ∑ j ∈ range 2873, (eqAtF r (4096 * t + j) * kF (q (4096 * t + j + 1 + 2 ^ 13 * l)) +
        eqAtF r (4096 * t + j) * (if l < 17 then kF (mOfB q t (j + 1) l) else 0)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [kF_yOfB, if_pos (by omega), show (4096 * t + j) / 4096 = t by omega,
      show (4096 * t + j) % 4096 = j by omega, mul_add]
  have p2 : ∑ x ∈ range 199, eqAtF r (4096 * t + (2873 + x)) * kF (yOfB q l (4096 * t + (2873 + x))) =
      ∑ x ∈ range 199, eqAtF r (4096 * t + (2873 + x)) * kF (q (4096 * t + (2873 + x) + 2 ^ 13 * (200 + l))) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [kF_yOfB, if_neg (by omega)]
  have p3 : ∑ x ∈ range 1024, eqAtF r (4096 * t + (3072 + x)) * kF (yOfB q l (4096 * t + (3072 + x))) =
      ∑ x ∈ range 1024, eqAtF r (4096 * t + (3072 + x)) *
        kF (q (4096 * t + (3072 + x) + 2 ^ 13 * (200 + l))) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [kF_yOfB, if_neg (by omega)]
  rw [p1, p2, p3, Finset.sum_add_distrib]
  abel

/-! ### The link lane by lane -/

/-- The link's shifted `Y` of lane `l`. -/
noncomputable def ypS (ρ : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ k ∈ range (2 ^ 13), scKF contRowsB ρ k * kF (yOfB q l k)

/-- The link's `in` of lane `l`. -/
noncomputable def inS (ρ : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ 13), eqAtF ρ x * kF (q (x + 2 ^ 13 * l))

/-- The stored rows' shifted `Y` of lane `l`. -/
noncomputable def stY (ρ : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ k ∈ range (2 ^ 13), scKF yStoreRows ρ k * kF (q (k + 2 ^ 13 * (200 + l)))

/-- `in` of lane `l` on the tested rows. -/
noncomputable def blkS (ρ : List E2) (q : Stack) (l : ℕ) : E2 :=
  (linkBlocks.map fun b ↦ eqAtF (ρ.drop b.2) b.1 *
    stepMleK 13 (blkPt ρ b.1 b.2) (fun x ↦ q (x + 2 ^ 13 * l))).sum

/-- The link's `M` of lane `l` on the rows `x < X`. -/
noncomputable def msgX (ρ : List E2) (q : Stack) (X l : ℕ) : E2 :=
  ∑ t ∈ range 2, eqAtF [ρ.getD 12 0] t * ∑ x ∈ range X, eqAtF (ρ.take 12) x * kF (mOfB q t x l)

/-- The virtual rows' message words of lane `l` in the link. -/
noncomputable def msgV (ρ : List E2) (q : Stack) (l : ℕ) : E2 :=
  ∑ t ∈ range 2, eqAtF [ρ.getD 12 0] t * ∑ j ∈ range 2873, eqAtF (ρ.take 12) (j + 1) * kF (mOfB q t (j + 1) l)

theorem link_point (ρ : List E2) (q : Stack) (l k : ℕ) (hk : k < 2 ^ 13) :
    scKF contRowsB ρ k * kF (yOfB q l k) =
      scKF yStoreRows ρ k * kF (q (k + 2 ^ 13 * (200 + l))) +
        ((if k + 1 ∈ yVirtRows then eqAtF ρ (k + 1) * kF (q (k + 1 + 2 ^ 13 * l)) else 0) +
          (if k + 1 ∈ yVirtRows then
            (if l < 17 then eqAtF ρ (k + 1) * kF (mOfB q (k / 4096) (k % 4096 + 1) l) else 0) else 0)) := by
  rw [kF_yOfB]
  unfold scKF
  by_cases hv : k % 4096 < 2873
  · have hV : k + 1 ∈ yVirtRows := mem_yVirtRows.2 (by omega)
    have hC : k + 1 ∈ contRowsB := mem_contRowsB.2 (by omega)
    have hS : k + 1 ∉ yStoreRows := fun h ↦ by have := mem_yStoreRows.1 h; omega
    rw [if_pos hv, if_pos hC, if_neg hS, if_pos hV, if_pos hV]
    split_ifs <;> ring
  · have hV : k + 1 ∉ yVirtRows := fun h ↦ by have := mem_yVirtRows.1 h; omega
    rw [if_neg hv, if_neg hV, if_neg hV, add_zero, add_zero]
    by_cases hC : k + 1 ∈ contRowsB
    · have hS : k + 1 ∈ yStoreRows := mem_yStoreRows.2 (by have := mem_contRowsB.1 hC; omega)
      rw [if_pos hC, if_pos hS]
    · have hS : k + 1 ∉ yStoreRows := fun h ↦ hC (mem_contRowsB.2 (by have := mem_yStoreRows.1 h; omega))
      rw [if_neg hC, if_neg hS]

/-- **The link of lane `l`**: the shifted `Y` plus `in` is the stored rows' shifted `Y`, `in` on the tested rows and
the virtual rows' message words. -/
theorem link_lane (ρ : List E2) (hρ : ρ.length = 13) (q : Stack) (l : ℕ) :
    ypS ρ q l + inS ρ q l = stY ρ q l + blkS ρ q l + (if l < 17 then msgV ρ q l else 0) := by
  have hB : blkS ρ q l = ∑ t ∈ range 2, ((fun k ↦ eqAtF ρ k * kF (q (k + 2 ^ 13 * l))) (4096 * t) +
      ∑ x ∈ range 199, (fun k ↦ eqAtF ρ k * kF (q (k + 2 ^ 13 * l))) (4096 * t + (2873 + x)) +
      (fun k ↦ eqAtF ρ k * kF (q (k + 2 ^ 13 * l))) (4096 * t + 2873) +
      ∑ x ∈ range 1024, (fun k ↦ eqAtF ρ k * kF (q (k + 2 ^ 13 * l))) (4096 * t + (3072 + x))) := by
    unfold blkS
    rw [linkBlocks_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    dsimp only
    rw [blk0 ρ hρ (by omega), blkA ρ hρ ht', blk0 ρ hρ (by omega), blkB ρ hρ ht']
  have hM : ∑ k ∈ range (2 ^ 13), (if k + 1 ∈ yVirtRows then
      (if l < 17 then eqAtF ρ (k + 1) * kF (mOfB q (k / 4096) (k % 4096 + 1) l) else 0) else 0) =
      (if l < 17 then msgV ρ q l else 0) := by
    by_cases hl : l < 17
    · simp only [if_pos hl]
      unfold msgV
      rw [sum_virt]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [show (4096 * t + j) / 4096 = t by omega, show (4096 * t + j) % 4096 = j by omega, Nat.add_assoc,
        eqAtF_half ρ hρ t (j + 1) (by omega)]
      ring
    · simp only [if_neg hl, ite_self, Finset.sum_const_zero]
  have hT := tele_link (fun k ↦ eqAtF ρ k * kF (q (k + 2 ^ 13 * l)))
  unfold ypS inS stY
  rw [Finset.sum_congr rfl fun k hk ↦ link_point ρ q l k (Finset.mem_range.1 hk), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hM, hB]
  linear_combination hT

/-- The virtual rows' message words against the link's `M`: rows `{0} ∪ [2874, 3072)` are left. -/
theorem msg_shift (ρ : List E2) (q : Stack) (l : ℕ) :
    msgV ρ q l + msgX ρ q 3072 l = msgX ρ q 3072 l + msgX ρ q 2874 l + msgX ρ q 1 l := by
  unfold msgV msgX
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have e := shift1 (fun x ↦ eqAtF (ρ.take 12) x * kF (mOfB q t x l)) 2873
  simp only [Nat.reduceAdd] at e
  rw [e]
  ring

/-! ### The weights against the stack -/

theorem dotS_wLaneB (rxy p : List E2) (base : ℕ) (hp : p.length = 13) (hb : base + 25 ≤ 2 ^ 9) (q : Stack) :
    dotS (wLaneB rxy p base) q =
      ∑ l ∈ range 25, lwB rxy l * stepMleK 13 p (fun x ↦ q (x + 2 ^ 13 * (base + l))) := by
  show dotS (fun pt ↦ ∑ l ∈ range 25, lwB rxy l * eqPt (p ++ bitsF (base + l) 9) pt) q = _
  rw [dotS_pts _ _ _ (fun l _ ↦ by simp [hp])]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [blockN (m := 22) hp rfl (by omega)]

theorem dotS_wMidB (r sl : List E2) (hr : r.length = 13) (q : Stack) :
    dotS (wMidB r sl) q = ∑ m ∈ range 8, eqAtF (sl.take 3) m * ∑ l ∈ range 25, lwB (sl.drop 3) l *
      stepMleK 13 r (fun x ↦ q (x + 2 ^ 13 * (25 * (m + 1) + l))) := by
  show dotS (fun pt ↦ ∑ i ∈ range 8 ×ˢ range 25, eqAtF (sl.take 3) i.1 * lwB (sl.drop 3) i.2 *
    eqPt (r ++ bitsF (25 * (i.1 + 1) + i.2) 9) pt) q = _
  rw [dotS_pts _ _ _ (fun i _ ↦ by simp [hr]), Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [blockN (m := 22) hr rfl (by norm_num; omega), mul_assoc]

theorem dotS_wNextB (r sl : List E2) (q : Stack) :
    dotS (wNextB r sl) q = ∑ l ∈ range 25, lwB (sl.drop 3) l * yNextS r q l := by
  show dotS (fun pt ↦ ∑ i ∈ range (2 ^ 13) ×ˢ range 25,
    (if i.1 + 1 ∈ yVirtRows then eqAtF r i.1 else 0) * lwB (sl.drop 3) i.2 *
      eqPt (bitsF (i.1 + 1) 13 ++ bitsF i.2 9) pt) q = _
  rw [dotS_pts _ _ _ (fun i _ ↦ by simp), Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  unfold yNextS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hv : k + 1 ∈ yVirtRows
  · have hk1 : k + 1 < 2 ^ 13 := (yVirtRows_bounds _ hv).2
    rw [blockN (m := 22) (bitsF_length _ _) rfl (by norm_num; omega), stepMleK_bits hk1]
    ring
  · rw [if_neg hv]
    ring

theorem dotS_wMsgB (r sl : List E2) (q : Stack) :
    dotS (wMsgB r sl) q = ∑ l ∈ range 17, lwB (sl.drop 3) l * yMsgS r q l := by
  show dotS (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 2873), lwB (sl.drop 3) i.1 *
      (eqAtF [r.getD 12 0] i.2.1 * eqAtF (r.take 12) i.2.2) *
    eqPt (bitsF (17 * (i.2.2 + 1) + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt) q = _
  rw [dotS_pts _ _ _ (fun i _ ↦ by simp), Finset.sum_product]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  unfold yMsgS
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [stepMleK_bits (by simp only [streamSlotB]; split <;> omega)]
  unfold mOfB
  ring

theorem dotS_wYB (kc : List E2) (q : Stack) :
    dotS (wYB kc) q = ∑ l ∈ range 25, eqAtF (kc.drop 13) l * stY (kc.take 13) q l := by
  show dotS (fun pt ↦ ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF yStoreRows (kc.take 13) i.1 *
    eqAtF (kc.drop 13) i.2 * eqPt (bitsF i.1 13 ++ bitsF (200 + i.2) 9) pt) q = _
  rw [dotS_pts _ _ _ (fun i _ ↦ by simp), Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  unfold stY
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [blockN (m := 22) (bitsF_length _ _) rfl (by norm_num; omega), stepMleK_bits hk']
  ring

theorem dotS_wLaneSB (lam p : List E2) (base n : ℕ) (hp : p.length = 13) (hb : base + n ≤ 2 ^ 9) (q : Stack) :
    dotS (wLaneSB lam p base n 9) q =
      ∑ l ∈ range n, eqAtF lam l * stepMleK 13 p (fun x ↦ q (x + 2 ^ 13 * (base + l))) := by
  show dotS (fun pt ↦ ∑ l ∈ range n, eqAtF lam l * eqPt (p ++ bitsF (base + l) 9) pt) q = _
  rw [dotS_pts _ _ _ (fun l _ ↦ by simp [hp])]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [blockN (m := 22) hp rfl (by omega)]

theorem sum_mul_listSum {α : Type} (L : List α) (n : ℕ) (c : ℕ → E2) (a : α → E2) (S : α → ℕ → E2) :
    ∑ l ∈ range n, c l * (L.map fun b ↦ a b * S b l).sum =
      (L.map fun b ↦ a b * ∑ l ∈ range n, c l * S b l).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    apply congrArg (· + _)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem dotS_wInB (kc : List E2) (hρ : (kc.take 13).length = 13) (q : Stack) :
    dotS (wInB kc) q = ∑ l ∈ range 25, eqAtF (kc.drop 13) l * blkS (kc.take 13) q l := by
  have hlow : ∀ b ∈ linkBlocks, b.2 ≤ 13 := by decide
  show dotS (fun pt ↦ (linkBlocks.map fun b ↦ eqAtF ((kc.take 13).drop b.2) b.1 *
    wLaneSB (kc.drop 13) (blkPt (kc.take 13) b.1 b.2) 0 25 9 pt).sum) q = _
  unfold blkS
  rw [dotS_listSum, sum_mul_listSum]
  refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
  rw [dotS_smul, dotS_wLaneSB _ _ _ _ (blkPt_length _ hρ _ (hlow b hb)) (by norm_num)]
  simp only [Nat.zero_add]

theorem dotS_wMXB (kc : List E2) (X : ℕ) (hX : X ≤ 3072) (q : Stack) :
    dotS (wMXB kc X) q = ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q X l := by
  show dotS (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range X), eqAtF (kc.drop 13) i.1 *
      (eqAtF [(kc.take 13).getD 12 0] i.2.1 * eqAtF ((kc.take 13).take 12) i.2.2) *
    eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt) q = _
  rw [dotS_pts _ _ _ (fun i _ ↦ by simp), Finset.sum_product]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  unfold msgX
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [stepMleK_bits (by simp only [streamSlotB]; split <;> omega)]
  unfold mOfB
  ring

theorem dotS_cXB (kc : List E2) (hρ : (kc.take 13).length = 13) (q : Stack) :
    dotS (cXB (lkOfB kc)).1 q = ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
      stepMleF 11 ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) (fun j ↦ xOfB q j l) := by
  show dotS (fun pt ↦ ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
    eqPt ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0] ++ bitsF (928 + l) 11) pt) q = _
  rw [dotS_pts _ _ _ (fun l _ ↦ by simp [hρ])]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [blockN (m := 22) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
  rfl

/-- **Claim 4 gives the link's zero test** with `Y = yOfB`. -/
theorem linkSum_of_holds {kc : List E2} (hρ : (kc.take 13).length = 13) {q : Stack}
    (hL : (cLinkB kc).Holds 22 q) :
    KsH.LinkSumB 12 10 contRowsB (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) kc := by
  have hL' : dotS (fun pt ↦ wYB kc pt + wInB kc pt + (wMXB kc 3072 pt + wMXB kc 2874 pt + wMXB kc 1 pt) +
      selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt) q = 0 := hL
  rw [dotS_add, dotS_add, dotS_add, dotS_add, dotS_add, dotS_smul, dotS_wYB, dotS_wInB kc hρ,
    dotS_wMXB kc 3072 (by norm_num), dotS_wMXB kc 2874 (by norm_num), dotS_wMXB kc 1 (by norm_num),
    dotS_cXB kc hρ] at hL'
  have hsum : ∑ l ∈ range 25, eqAtF (kc.drop 13) l * ypS (kc.take 13) q l +
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l * inS (kc.take 13) q l =
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l * stY (kc.take 13) q l +
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l * blkS (kc.take 13) q l +
      ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgV (kc.take 13) q l := by
    rw [← sum_lt17, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_add, link_lane _ hρ q l]
    split_ifs <;> ring
  have hmsg : ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgV (kc.take 13) q l +
      ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q 3072 l =
      ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q 3072 l +
      ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q 2874 l +
      ∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q 1 l := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_add, msg_shift, mul_add, mul_add]
  unfold KsH.LinkSumB
  rw [ksSplit_eq]
  show (∑ l ∈ range 25, eqAtF (kc.drop 13) l * ypS (kc.take 13) q l) +
      (∑ l ∈ range 25, eqAtF (kc.drop 13) l * inS (kc.take 13) q l) +
      (∑ l ∈ range 17, eqAtF (kc.drop 13) l * msgX (kc.take 13) q 3072 l) +
      selXHF 12 10 (kc.take 13) * ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
        stepMleF 11 ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) (fun j ↦ xOfB q j l) = 0
  linear_combination hsum + hmsg + hL'

/-- **Claim 2 gives the unified middle and output sum** with `Y = yOfB`. -/
theorem midSum_of_holds {o : KBB.SpOutB} (hr : o.1.length = 13) {q : Stack} (hO : (cOutB o).Holds 22 q) :
    KBB.MidSumB 13 (spOfB q) (yOfB q) o.1 (o.2.2.1.sl.take 3) ((o.2.2.1.sl.drop 3).take 3)
      (o.2.2.1.sl.drop 6) = o.2.2.1.cout := by
  have hO' : dotS (fun pt ↦ wMidB o.1 o.2.2.1.sl pt +
      eqAtF (o.2.2.1.sl.take 3) 7 * (wLaneB (o.2.2.1.sl.drop 3) o.1 200 pt +
        ∑ t ∈ range 2,
          ((eqAtF (o.1.drop 0) (4096 * t + 2873) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (4096 * t + 2873) 0) 200 pt +
            eqAtF (o.1.drop 1) (2048 * t + 1437) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (2048 * t + 1437) 1) 200 pt +
            eqAtF (o.1.drop 2) (1024 * t + 719) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (1024 * t + 719) 2) 200 pt +
            eqAtF (o.1.drop 6) (64 * t + 45) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (64 * t + 45) 6) 200 pt +
            eqAtF (o.1.drop 7) (32 * t + 23) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (32 * t + 23) 7) 200 pt) +
          eqAtF (o.1.drop 10) (3 + 4 * t) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (3 + 4 * t) 10) 200 pt)) +
      eqAtF (o.2.2.1.sl.take 3) 7 * wNextB o.1 o.2.2.1.sl pt +
      eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt) q = o.2.2.1.cout := hO
  generalize o.2.2.1.sl = sl at hO' ⊢
  generalize o.2.2.1.cout = cout at hO' ⊢
  generalize o.1 = r at hr hO' ⊢
  have hst : dotS (fun pt ↦ ∑ t ∈ range 2,
      ((eqAtF (r.drop 0) (4096 * t + 2873) * wLaneB (sl.drop 3) (blkPt r (4096 * t + 2873) 0) 200 pt +
        eqAtF (r.drop 1) (2048 * t + 1437) * wLaneB (sl.drop 3) (blkPt r (2048 * t + 1437) 1) 200 pt +
        eqAtF (r.drop 2) (1024 * t + 719) * wLaneB (sl.drop 3) (blkPt r (1024 * t + 719) 2) 200 pt +
        eqAtF (r.drop 6) (64 * t + 45) * wLaneB (sl.drop 3) (blkPt r (64 * t + 45) 6) 200 pt +
        eqAtF (r.drop 7) (32 * t + 23) * wLaneB (sl.drop 3) (blkPt r (32 * t + 23) 7) 200 pt) +
      eqAtF (r.drop 10) (3 + 4 * t) * wLaneB (sl.drop 3) (blkPt r (3 + 4 * t) 10) 200 pt)) q =
      ∑ l ∈ range 25, lwB (sl.drop 3) l * yStoreS r q l := by
    rw [dotS_sum]
    unfold yStoreS
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dotS_add, dotS_add, dotS_add, dotS_add, dotS_add,
      dotS_smul, dotS_smul, dotS_smul, dotS_smul, dotS_smul, dotS_smul,
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [dotS_add, dotS_add, dotS_add, dotS_smul, dotS_smul, dotS_smul, dotS_add, dotS_wMidB r sl hr,
    dotS_wLaneB _ _ _ hr (by norm_num), hst, dotS_wNextB, dotS_wMsgB] at hO'
  have e8 := Finset.sum_range_succ (fun m ↦ eqAtF (sl.take 3) m * ∑ l ∈ range 25, lwB (sl.drop 3) l *
      stepMleK 13 r (fun x ↦ q (x + 2 ^ 13 * (25 * (m + 1) + l)))) 7
  simp only [Nat.reduceAdd, Nat.reduceMul] at e8
  have hY : ∑ l ∈ range 25, lwB (sl.drop 3) l * stepMleK 13 r (yOfB q l) =
      ∑ l ∈ range 25, lwB (sl.drop 3) l * yStoreS r q l + ∑ l ∈ range 25, lwB (sl.drop 3) l * yNextS r q l +
        ∑ l ∈ range 17, lwB (sl.drop 3) l * yMsgS r q l := by
    rw [← sum_lt17, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [yMle r hr q l]
    split_ifs <;> ring
  have hd3 : (sl.drop 3).drop 3 = sl.drop 6 := by simp
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  unfold KBB.MidSumB
  rw [← hd3]
  show (∑ m ∈ range 7, eqAtF (sl.take 3) m * ∑ l ∈ range 25, lwB (sl.drop 3) l *
      stepMleK 13 r (fun x ↦ q (x + 2 ^ 13 * (25 * (m + 1) + l)))) +
    eqAtF (sl.take 3) 7 * ∑ l ∈ range 25, lwB (sl.drop 3) l * stepMleK 13 r (yOfB q l) = cout
  linear_combination hO' + eqAtF (sl.take 3) 7 * hY - e8 -
    (eqAtF (sl.take 3) 7 * ∑ l ∈ range 25, lwB (sl.drop 3) l *
      stepMleK 13 r (fun x ↦ q (x + 2 ^ 13 * (200 + l)))) * h2

/-- **The shape-B sponge claims give the multi-segment core's and the two-half link's** at 22 stack variables. -/
theorem claims_of_holdsB {o : KBB.SpOutB} (hs : KBB.SpongeShapeB 13 o) {kc : List E2}
    (hc : kc.length = 12 + 1 + 5) {q : Stack} (hH : (spSB o kc).Holds 22 q) :
    KsH.LinkSumB 12 10 contRowsB (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) kc ∧
      KBB.SpongeClaimsB 13 25 (spOfB q) (yOfB q) o := by
  obtain ⟨hr, -, -, -, -, hpt, hsl⟩ := hs
  have hρ : (kc.take 13).length = 13 := by simp [hc]
  have hC : ∀ c ∈ (spSB o kc).claims, c.Holds 22 q := hH.2
  refine ⟨?_, ?_, ⟨hpt, hsl, ?_⟩⟩
  · exact linkSum_of_holds hρ (hC (cLinkB kc) (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact midSum_of_holds hr (hC _ List.mem_cons_self)
  · have key : ∀ i : ℕ, ∑ x : Fin (2 ^ 22), eqPt (o.2.2.2.pt ++ bitsF 0 1) (boolPt 22 x) * bitE (q x) i =
        ∑ x ∈ range (2 ^ (13 + 8)), eqAtF o.2.2.2.pt x * bitF ((spOfB q x).toBitVec.getLsbD i) := fun i ↦ by
      rw [Fin.sum_univ_eq_sum_range
        (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 0 1) (boolPt 22 x) * bitE (q x) i)]
      have hlen : (o.2.2.2.pt ++ bitsF 0 1 : List E2).length = 22 := by simp [hpt]
      rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
      refine (sum_block hpt (by norm_num : 0 < 2 ^ 1) (fun n ↦ bitE (q n) i)).trans ?_
      exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; simp [spOfB]
    have h1 : ∑ z ∈ range 64, o.2.2.2.om.getD z 0 *
        ∑ x : Fin (2 ^ 22), eqPt (o.2.2.2.pt ++ bitsF 0 1) (boolPt 22 x) * bitE (q x) z = o.2.2.2.v := hH.1
    rw [← h1]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [key z]

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The shape-B sponge body**: multi-segment caller and core at `h = 13` with the link relation carried,
the two-half link (`hh = 12, xl = 10`) with the caller's claims carried, then the placement. -/
noncomputable def bodySpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB (Doomed C (fun q ↦ SGoodB (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KBB.spongeSpecMulti 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (stk q))
      (fun q ↦ yOfB (stk q)) (fun q ↦ LinkRelB (stk q) ∧ R q)).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KBB.SpongeShapeB 13 o then
    ((ksLinkSpecB hst hcard 12 10 (by norm_num) contRowsB contRowsB_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ KBB.SpongeClaimsB 13 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
        (spSB o kc)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 hH).1, (claims_of_holdsB hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The schedule and no commitment -/

/-- `b1-link`: shape B's link items, the coordinates only (`ρ ‖ λ`, `G(1)` each). -/
def linkItemsB (hk : ℕ) : List Item := rep (hk + 5) [.G 1]

theorem ksLinkB_follows (L : List V.Lev) (hh : ℕ) :
    Follows (ksLinkProgB hh) (opsOf L (linkItemsB (hh + 1))) :=
  (QK.fq_e2Samples L _ 1 _).follows

/-- Shape B's sponge items (`rf7`): multi-segment caller and core with the riders at `h = 13`, the link at
`h = 13`. -/
theorem spongePart_P17B : legacyPartB P17B = KBB.spItemsR 13 ++ linkItemsB 13 := by
  decide +kernel

/-- **The shape-B sponge body without riders follows its own items** (the pre-`rf7` schedule; `legacyPartB P17B`
is the riders' schedule, followed by `spongeBodyR`). -/
theorem spongeBodyB_follows (L : List V.Lev) :
    Follows spongeBodyB (opsOf L (KBB.spItemsB 13 ++ linkItemsB 13)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (KBB.spCaller6Multi_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

/-- **The shape-B sponge body commits nothing.** -/
theorem spongeBodyB_noCommit : Stmt.noCommit spongeBodyB := by
  refine QK.nc_of_follows (spongeBodyB_follows []) ?_
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KBB.spItemsB_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (by simp [QK.AllS, QK.simpleB])
        (QK.allS_append (KBB.allS_headB 13) (QK.allS_rep (QK.allS_rnd 2 2) _)))
  · rw [linkItemsB]
    exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _

/-! ## `d2`: the sponge phase on the logical stack `Dup.dupS q` -/

/-- The stream words are not duplicated cells. -/
theorem mOfB_dup (q : Stack) : mOfB (Dup.dupS q) = mOfB q := by
  funext t x l
  unfold mOfB
  exact Dup.dupS_of_ge q (by unfold streamSlotB; split_ifs <;> omega)

/-- `X` is not duplicated. -/
theorem xOfB_dup (q : Stack) : xOfB (Dup.dupS q) = xOfB q := by
  funext i l
  unfold xOfB
  exact Dup.dupS_of_ge q (by omega)

/-- A point weight at a sub-slot (nine bits above 13 row bits) vanishes on the cube points of the other sub-slots. -/
theorem eqPt_slot_zero {p : List E2} (hp : p.length = 13) {s x : ℕ} (hs : s < 2 ^ 9) (hx : x < 2 ^ 22)
    (hne : x / 2 ^ 13 ≠ s) : eqPt (p ++ bitsF s 9) (boolPt 22 x) = 0 := by
  rw [eqPtN (by simp [hp]), eqAtF_append, hp, eqAtF_bitsF_lt hs (by omega), if_neg hne, mul_zero]

theorem wLaneB_zero (rxy p : List E2) (hp : p.length = 13) {x : ℕ} (hx : x < 2 ^ 22) (hk : 225 * 2 ^ 13 ≤ x) :
    wLaneB rxy p 200 (boolPt 22 x) = 0 := by
  unfold wLaneB
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [eqPt_slot_zero hp (by omega) hx (by omega), mul_zero]

theorem wLaneSB_zero (lam p : List E2) (hp : p.length = 13) {x : ℕ} (hx : x < 2 ^ 22) (hk : 225 * 2 ^ 13 ≤ x) :
    wLaneSB lam p 0 25 9 (boolPt 22 x) = 0 := by
  unfold wLaneSB
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [eqPt_slot_zero hp (by omega) hx (by omega), mul_zero]

/-- Claim 2's `SP`/`Y` weight lives on the sub-slots below 225. -/
theorem cOutP_zero {o : KBB.SpOutB} (hr : o.1.length = 13) (x : ℕ) (hx : x < 2 ^ 22) (_ : 7680 ≤ x % 8192)
    (hk : 225 * 2 ^ 13 ≤ x) : cOutP o (boolPt 22 x) = 0 := by
  have hmid : wMidB o.1 o.2.2.1.sl (boolPt 22 x) = 0 := by
    unfold wMidB
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_product.1 hi
    have h1 := Finset.mem_range.1 hi'.1
    have h2 := Finset.mem_range.1 hi'.2
    rw [eqPt_slot_zero hr (by omega) hx (by omega), mul_zero]
  have hnext : wNextB o.1 o.2.2.1.sl (boolPt 22 x) = 0 := by
    unfold wNextB
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have h2 := Finset.mem_range.1 hl
    dsimp only
    rw [eqPt_slot_zero (p := bitsF (k + 1) 13) (s := l) (bitsF_length _ _) (by omega) hx (by omega), mul_zero]
  have hblk : ∑ t ∈ range 2,
      ((eqAtF (o.1.drop 0) (4096 * t + 2873) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (4096 * t + 2873) 0) 200 (boolPt 22 x) +
        eqAtF (o.1.drop 1) (2048 * t + 1437) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (2048 * t + 1437) 1) 200 (boolPt 22 x) +
        eqAtF (o.1.drop 2) (1024 * t + 719) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (1024 * t + 719) 2) 200 (boolPt 22 x) +
        eqAtF (o.1.drop 6) (64 * t + 45) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (64 * t + 45) 6) 200 (boolPt 22 x) +
        eqAtF (o.1.drop 7) (32 * t + 23) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (32 * t + 23) 7) 200 (boolPt 22 x)) +
      eqAtF (o.1.drop 10) (3 + 4 * t) * wLaneB (o.2.2.1.sl.drop 3) (blkPt o.1 (3 + 4 * t) 10) 200 (boolPt 22 x)) =
      0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk,
      wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk,
      wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk,
      wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk,
      wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk,
      wLaneB_zero _ _ (blkPt_length o.1 hr _ (by omega)) hx hk]
    simp only [mul_zero, add_zero]
  unfold cOutP
  rw [hmid, hnext, wLaneB_zero _ _ hr hx hk, hblk]
  simp only [add_zero, mul_zero]

/-- Claim 4's `SP`/`Y` weight lives on the sub-slots below 225. -/
theorem cLinkP_zero {kc : List E2} (hρ : (kc.take 13).length = 13) (x : ℕ) (hx : x < 2 ^ 22)
    (_ : 7680 ≤ x % 8192) (hk : 225 * 2 ^ 13 ≤ x) : cLinkP kc (boolPt 22 x) = 0 := by
  have hlow : ∀ b ∈ linkBlocks, b.2 ≤ 13 := by decide
  have hY : wYB kc (boolPt 22 x) = 0 := by
    unfold wYB
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have h2 := Finset.mem_range.1 hl
    dsimp only
    rw [eqPt_slot_zero (p := bitsF k 13) (s := 200 + l) (bitsF_length _ _) (by omega) hx (by omega), mul_zero]
  have hI : wInB kc (boolPt 22 x) = 0 := by
    unfold wInB
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    rw [wLaneSB_zero _ _ (blkPt_length _ hρ _ (hlow b hb)) hx hk, mul_zero]
  unfold cLinkP
  rw [hY, hI, add_zero]

theorem yMsgS_dup (r : List E2) (q : Stack) (l : ℕ) : yMsgS r (Dup.dupS q) l = yMsgS r q l := by
  unfold yMsgS
  rw [mOfB_dup]

theorem msgX_dup (ρ : List E2) (q : Stack) (X l : ℕ) : msgX ρ (Dup.dupS q) X l = msgX ρ q X l := by
  unfold msgX
  rw [mOfB_dup]

/-- **Claim 2 on the committed stack is claim 2 on the logical stack.** -/
theorem dot_cOutD {o : KBB.SpOutB} (hr : o.1.length = 13) (q : Stack) :
    dotS (cOutD o).1 q = dotS (cOutB o).1 (Dup.dupS q) := by
  have e2 : dotS (Dup.pushW (cOutP o)) q = dotS (cOutP o) (Dup.dupS q) := Dup.sum_pushW _ (cOutP_zero hr) q
  have e1 : dotS (cOutD o).1 q = dotS (cOutB o).1 (Dup.dupS q) := by
    show dotS (fun pt ↦ Dup.pushW (cOutP o) pt + eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt) q =
      dotS (fun pt ↦ cOutP o pt + eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt) (Dup.dupS q)
    rw [dotS_add, dotS_add, dotS_smul, dotS_smul, dotS_wMsgB, dotS_wMsgB, e2]
    simp only [yMsgS_dup]
  exact e1

theorem holds_cOutD {o : KBB.SpOutB} (hr : o.1.length = 13) (q : Stack) :
    (cOutD o).Holds 22 q ↔ (cOutB o).Holds 22 (Dup.dupS q) := by
  have e2 : dotS (Dup.pushW (cOutP o)) q = dotS (cOutP o) (Dup.dupS q) := Dup.sum_pushW _ (cOutP_zero hr) q
  have e1 : dotS (cOutD o).1 q = dotS (cOutB o).1 (Dup.dupS q) := by
    show dotS (fun pt ↦ Dup.pushW (cOutP o) pt + eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt) q =
      dotS (fun pt ↦ cOutP o pt + eqAtF (o.2.2.1.sl.take 3) 7 * wMsgB o.1 o.2.2.1.sl pt) (Dup.dupS q)
    rw [dotS_add, dotS_add, dotS_smul, dotS_smul, dotS_wMsgB, dotS_wMsgB, e2]
    simp only [yMsgS_dup]
  exact Iff.of_eq (congrArg (· = o.2.2.1.cout) e1)

/-- **Claim 4 on the committed stack is claim 4 on the logical stack.** -/
theorem holds_cLinkD {kc : List E2} (hρ : (kc.take 13).length = 13) (q : Stack) :
    (cLinkD kc).Holds 22 q ↔ (cLinkB kc).Holds 22 (Dup.dupS q) := by
  have e2 : dotS (Dup.pushW (cLinkP kc)) q = dotS (cLinkP kc) (Dup.dupS q) := Dup.sum_pushW _ (cLinkP_zero hρ) q
  have e1 : dotS (cLinkD kc).1 q = dotS (cLinkB kc).1 (Dup.dupS q) := by
    show dotS (fun pt ↦ Dup.pushW (cLinkP kc) pt + (wMXB kc 3072 pt + wMXB kc 2874 pt + wMXB kc 1 pt) +
        selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt) q =
      dotS (fun pt ↦ cLinkP kc pt + (wMXB kc 3072 pt + wMXB kc 2874 pt + wMXB kc 1 pt) +
        selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt) (Dup.dupS q)
    rw [dotS_add, dotS_add, dotS_add, dotS_add, dotS_smul, dotS_add, dotS_add, dotS_add, dotS_add, dotS_smul,
      dotS_wMXB kc 3072 (by norm_num), dotS_wMXB kc 2874 (by norm_num), dotS_wMXB kc 1 (by norm_num),
      dotS_wMXB kc 3072 (by norm_num), dotS_wMXB kc 2874 (by norm_num), dotS_wMXB kc 1 (by norm_num),
      dotS_cXB kc hρ, dotS_cXB kc hρ, e2]
    simp only [msgX_dup, xOfB_dup]
  exact Iff.of_eq (congrArg (· = (0 : E2)) e1)

/-- **The pushed sponge output on the committed stack gives the sponge output on the logical stack.** -/
theorem holdsB_of_holdsD {o : KBB.SpOutB} (hr : o.1.length = 13) {kc : List E2} (hρ : (kc.take 13).length = 13)
    {q : Stack} (h : HoldsD (spSD o kc) q) : (spSB o kc).Holds 22 (Dup.dupS q) := by
  refine ⟨h.1, fun c hc ↦ ?_⟩
  simp only [spSB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (holds_cOutD hr q).1 (h.2 _ List.mem_cons_self)
  · exact (holds_cLinkD hρ q).1 (h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))

open Classical in
/-- **The shape-B sponge body on the committed stack** (`d2`): `bodySpecB` on the logical stacks `Dup.dupS (stk q)`,
with the pushed claims on the committed stacks. -/
noncomputable def bodySpecD (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyD (Doomed C (fun q ↦ SGoodD (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ HoldsD out (stk q) ∧ R q) hist) εS 0 0 :=
  ((KBB.spongeSpecMulti 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (Dup.dupS (stk q)))
      (fun q ↦ yOfB (Dup.dupS (stk q))) (fun q ↦ LinkRelB (Dup.dupS (stk q)) ∧ R q)).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KBB.SpongeShapeB 13 o then
    ((ksLinkSpecB hst hcard 12 10 (by norm_num) contRowsB contRowsB_bounds
        (fun q ↦ spOfB (Dup.dupS (stk q))) (fun q x l ↦ yOfB (Dup.dupS (stk q)) l x)
        (fun q ↦ mOfB (Dup.dupS (stk q))) (fun q ↦ xOfB (Dup.dupS (stk q)))
        (fun q ↦ KBB.SpongeClaimsB 13 25 (spOfB (Dup.dupS (stk q))) (yOfB (Dup.dupS (stk q))) o ∧ R q)).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ HoldsD out (stk q) ∧ R q) hist)
        (spSD o kc)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 (holdsB_of_holdsD hs.1 (by simp [hd.1]) hH)).1,
          (claims_of_holdsB hs hd.1 (holdsB_of_holdsD hs.1 (by simp [hd.1]) hH)).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The shape-B sponge body (`d2`) without riders follows its own items** (the pre-`rf7` schedule). -/
theorem spongeBodyD_follows (L : List V.Lev) :
    Follows spongeBodyD (opsOf L (KBB.spItemsB 13 ++ linkItemsB 13)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (KBB.spCaller6Multi_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

/-- **The shape-B sponge body (`d2`) commits nothing.** -/
theorem spongeBodyD_noCommit : Stmt.noCommit spongeBodyD := by
  refine QK.nc_of_follows (spongeBodyD_follows []) ?_
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KBB.spItemsB_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (by simp [QK.AllS, QK.simpleB])
        (QK.allS_append (KBB.allS_headB 13) (QK.allS_rep (QK.allS_rnd 2 2) _)))
  · rw [linkItemsB]
    exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _


/-! ## `rf7`: the sponge body with the typed sumchecks riding -/

/-- **The shape-B sponge body with the riders** (`rf7`): `spongeBodyD` on `KBB.spCaller6MultiR`; also returns what
the riders hand to the typed end. -/
def spongeBodyR : VerifierProgram (SpOutD × Lvm6.Ride.RideOut) :=
  KBB.spCaller6MultiR 13 >>= fun o ↦ ksLinkProgB 12 >>= fun kc ↦ pure (spSD o.1 kc, o.2)


open Classical in
/-- **The shape-B sponge body with the riders** (`rf7`): `bodySpecD` with the rider's zero test carried in and
the wiring's end value carried out: from doom of "`SGoodD`, the zero test on 21 bits, `R`" to doom of "`HoldsD` of
the sponge's output, `w_fin = W q γ x* r_y`, `R`"; both rider points have 21 coordinates. -/
noncomputable def bodySpecR (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (Rd : Lvm6.Ride.Rider β)
    (stk : β → Stack) (R : β → Prop) :
    Spec spongeBodyR (Doomed C (fun q ↦ SGoodD (stk q) ∧ ZeroOnF (Rd.δ q) [] 21 ∧ R q))
      (fun out hist ↦ out.2.xpt.length = 21 ∧ out.2.ry.length = 21 ∧
        Doomed C (fun q ↦ HoldsD out.1 (stk q) ∧
          out.2.wfin = Rd.W q out.2.γ out.2.xpt out.2.ry ∧ R q) hist) εS 0 0 :=
  ((KBB.spongeSpecMultiR 25 le_rfl hst hcard Rd (fun q ↦ spOfB (Dup.dupS (stk q)))
      (fun q ↦ yOfB (Dup.dupS (stk q))) (fun q ↦ LinkRelB (Dup.dupS (stk q)) ∧ R q)).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, hz, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KBB.SpongeShapeB 13 o.1 ∧ o.2.xpt.length = 21 ∧ o.2.ry.length = 21 then
    ((ksLinkSpecB hst hcard 12 10 (by norm_num) contRowsB contRowsB_bounds
        (fun q ↦ spOfB (Dup.dupS (stk q))) (fun q x l ↦ yOfB (Dup.dupS (stk q)) l x)
        (fun q ↦ mOfB (Dup.dupS (stk q))) (fun q ↦ xOfB (Dup.dupS (stk q)))
        (fun q ↦ KBB.SpongeClaimsB 13 25 (spOfB (Dup.dupS (stk q))) (yOfB (Dup.dupS (stk q))) o.1 ∧
          o.2.wfin = Rd.W q o.2.γ o.2.xpt o.2.ry ∧ R q)).some.mono
      (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨hl, hc, hw, hR⟩ ↦ ⟨hc, hw, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun (out : SpOutD × Lvm6.Ride.RideOut) hist ↦ out.2.xpt.length = 21 ∧
          out.2.ry.length = 21 ∧ Doomed C (fun q ↦ HoldsD out.1 (stk q) ∧
            out.2.wfin = Rd.W q out.2.γ out.2.xpt out.2.ry ∧ R q) hist)
        (spSD o.1 kc, o.2)).mono
      (fun _ hd ↦ ⟨hs.2.1, hs.2.2, Doomed.mono hd.2 fun q ⟨hH, hw, hR⟩ ↦
        ⟨(claims_of_holdsB hs.1 hd.1 (holdsB_of_holdsD hs.1.1 (by simp [hd.1]) hH)).1,
          (claims_of_holdsB hs.1 hd.1 (holdsB_of_holdsD hs.1.1 (by simp [hd.1]) hH)).2, hw, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs ⟨hd.1, hd.2.1, hd.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The shape-B sponge body with the riders follows `legacyPartB P17B`** (`rf7`). -/
theorem spongeBodyR_follows (L : List V.Lev) : Follows spongeBodyR (opsOf L (legacyPartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (KBB.spCaller6MultiR_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

/-- **The shape-B sponge body with the riders commits nothing.** -/
theorem spongeBodyR_noCommit : Stmt.noCommit spongeBodyR := by
  refine QK.nc_of_follows (spongeBodyR_follows []) ?_
  rw [spongePart_P17B]
  refine QK.ops_nocap [] _ (QK.allS_append (KBB.allS_spItemsR 13) ?_)
  rw [linkItemsB]
  exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _

end Lvm6.SPB
