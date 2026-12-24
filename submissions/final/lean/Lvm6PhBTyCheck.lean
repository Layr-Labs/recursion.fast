import Lvm6KMultiShapeB
import Lvm6Q2Factor
import LvmWhirPathR
import PackedBundle0178Part1
import LvmE2QFieldCorrect
import PackedBundle0172
import Lvm6VHdr
import PackedBundle0156Part1
import Lvm6MultiaffBase
import PackedBundle0144Part1
import Lvm6WhirProg
import Lvm6TyStmt
import PackedBundle0187Part1
import PackedBundle0181Part1
import Lvm6WhirST

section BroadPackedBundle0200
section ScopeLvm6SpProg
-- New for lvm6 (WP SPH): the sponge phase of `prog6` (FORMAT6 v2.5.3 §6.3): K1's caller and core
-- `spCaller6 13`, then season 1's link `ksLinkProgE2 13 10 contRows6`, the output placed on the stack
-- as WP S's `TreeOut` (the sponge slices and claims 16–45 of §6.5).





/-!
# The sponge phase `spongePhase6`

Zero-RMFE multi-segment (`D = 3, S = 8`, `κ_s = 12`) sponge caller `KB.spCaller6Multi 12`, then season 1's link
`ksLinkProgE2 12 10 contRows6`, placed on Strike 2A (`place17`, 42 lanes):
* `SP`: slots 0–3 (active sub-slots `0..199` of `2^20` at offset `0`, selector `0` on `4` bits);
* `STREAM`: slot 8 (word `17x + ℓ + 2^18·8`);
* `Y`: `3·2^18 + 32·2^12` (`yIdx = 224`, 25 lanes of `2^12`);
* `X`: `3·2^18 + 8·2^12` (`xIdx = 800`, 17 lanes of `2^10`, `xGrp = 5`).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

/-- **The continuation rows of check L3** (`B = 2,883`, `K₁ = 3,471`, `K₂ = 3,936`). -/
def contRows6 : List ℕ :=
  ((List.range (2954 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
    (List.range 31).map (3936 + 1 + ·)

/-- What the link returns: `kchal = ρ ++ λ`, `(ρ', final)`, `vals = (Y, in, M, X)`. -/
abbrev LinkOut : Type := List E2 × (List E2 × E2) × List E2

/-- Claim 16: `sp̃(r, ϱm) = c_out` on `SP` (block `2` of `2^20`, selector `2` on `2` bits). -/
def cOut (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) pt, o.2.2.1.cout)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (block `736 + ℓ` of `2^12` words). -/
def cTied (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (736 + l) 10) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cY (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (736 + l) 10) pt,
    lk.2.2.getD 0 0)

/-- Claim 43: `Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', slot ℓ) = in` (block `512 + ℓ`). -/
def cIn (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (512 + l) 10) pt,
    lk.2.2.getD 1 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<3072} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word
`17x + ℓ` (at `45·2^16`). -/
def cM (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range 3072, eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<10}) = X` (block `2848 + ℓ` of `2^10` words). -/
def cX (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 12) l *
      eqPt (lk.2.1.1.take 10 ++ bitsF (2848 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- **The sponge batch's output as WP S's `TreeOut`** (FORMAT6 §6.5 order, claims 16–45). -/
def spS (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 2 2, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOut o :: ((List.range 25).map (cTied o) ++ [cY lk, cIn lk, cM lk, cX lk])⟩

/-- The shapes the sponge phase serves: a stack of `2^22` words and `P17`'s multi-segment sponge items. -/
def SpShapeOK (sh : Shape) : Prop := sh.M = 22 ∧ sh.spongePart = P17.spongePart

instance (sh : Shape) : Decidable (SpShapeOK sh) := by
  unfold SpShapeOK; infer_instance

/-- The multi-segment caller and core (`2^12` rows, `D = 3, S = 8`, 25 tied lanes), the link (`xl = 10`), the placement. -/
def spongeBody : VerifierProgram TreeOut :=
  KB.spCaller6Multi 12 >>= fun o ↦ ksLinkProgE2 12 10 contRows6 >>= fun lk ↦ pure (spS o lk)

/-- **The sponge phase of `prog6`** (FORMAT6 §6.3). -/
def spongePhase6 (sh : Shape) (_x : Hdr) : VerifierProgram TreeOut :=
  if SpShapeOK sh then spongeBody else VerifierProgram.fail

end Lvm6.SP

end ScopeLvm6SpProg

section ScopeLvm6QKStmt
-- New for lvm6 (WP CB). The frozen statements of the child-verification circuit's Keccak family:
-- the node circuit's re-execution of the child's tree batch, sponge caller and sponge link
-- (`docs/lvm6/stages/CB-circuit.md`). Season 1's builder (`Lvm.Loop.Build`, `BM`), its `E2` kit
-- (`LvmE2QWKit`) and its gadget logic (`HsA`, `LvmE2QLSem`), as CA uses them.







/-!
# CB's frozen statements

**The `V` side is K1's DSL programs.** The node circuit re-executes the child's Keccak phases:
`treeProg κ` (FORMAT6 §6.2), `spCaller6 h` (§6.3 with §T's caller) and season 1's
`ksLinkProgE2` (§T's link). A HAR (honest arithmetisation relation) says: on a memory where the
gadget's rows and gated assertions hold (`HsA`, gate `1`), for every event list whose
observables are the stream lanes (`EvMatch`) and whose ground draws pass their grinds on the PoW
lane (`PowLay`), the program **returns** after exactly those events (`after evs = some (ret out)`)
and the gadget's output cells are `out`'s fields (`Rep`). With `after_bind_append` the phases
compose along the child's whole program, so `node6` chains them in schedule order.

* **Stream geometry** (FORMAT6 §3, §4): an entry is `enc64 |q|` (1 lane), the query, the answer
  (4 lanes); a chain query is `st` (4 lanes) then `buf`. `layItems its a` lays FORMAT6 items
  (`Lvm6.Item`, WP-S's type) from the lane `a` of the current entry's `buf`: `E k` = `k` scalars
  of 2 lanes, `K k` = `k` lanes, `G g` = the nonce lane, then the answer (next entry's `buf` 10
  lanes on), `D k` = `k` answers with empty `buf` (9 lanes apart).
* **Events** (`LEv`): `e a` an `E2` scalar at lanes `a, a+1`; `k a` an 8-byte word at `a` (a `K`
  word or a nonce); `d a g` a draw whose answer starts at `a`, its PoW lane `a + 2` at grind `g`
  (`g = 0`: further draw, no check). `EvMatch` asks only what the programs observe (`e2OfE` of a
  scalar, lane 0 of a word, the three lanes of an answer), so it holds for any codec that puts the
  stream bytes into those limbs.
* **The statements** take the generator as an argument (CB's gadgets land against them, a proof
  never changes them): `TreeHarStmt G` (CB-1), `SpHarStmt G` (CB-2), `LinkHarStmt G` (CB-3).
  `treeItems κ`, `spItems h` are WP-S's `treePart`/`keccakCore` at `κ`, so the layouts follow
  `sched6` (`treeItems_P18` (in `Lvm6P18Park` since INT11), `treeItems_P17`: equal to `P18.treePart`, `P17.treePart`, by `rfl`).

Category: the programs and `Lvm6.Item` are frozen elsewhere (K1, S); `layItems`, `EvMatch`,
`PowLay`, `Har` and the `Rep` relations are Category A (specification of intent, CB).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-! ## Stream geometry and events -/

/-- An event slot of a phase: an `E2` scalar at lanes `a, a+1`; an 8-byte word at `a`; a draw
whose answer starts at `a` (PoW lane `a + 2`) at grind `g`. -/
inductive LEv where
  | e (a : ℕ)
  | k (a : ℕ)
  | d (a g : ℕ)
  deriving DecidableEq, Repr

/-- The further draws of `pos i g` at the node's shape `P17` (`draws − 1`; PORT17: level 2 has 3, not 4). -/
def posD (i : ℕ) : ℕ := (P17.levs.getD i default).draws - 1

/-- The lanes of `cap i` at the node's shape `P17`: `32·2^lv` bytes. -/
def capL (i : ℕ) : ℕ := 4 * 2 ^ (P17.levs.getD i default).lv

/-- **The event slots of FORMAT6 items** laid from lane `a` (the current entry's `buf`): `G g`'s
nonce at `a`, its answer at `a + 1`, the next `buf` at `a + 10`; a further draw's answer at `a`,
the next `buf` at `a + 9`; a bind `B` is one such draw (grind 0, value ignored). `pos i g` is laid as
V1's walk reads it (FORMAT6 v2.5.3 §5, CA2's `itOfs`): its ground group `G g`, then `D(draws − 1)`
(`posD i`, level `i` of `P17`); a cap `cap i` occupies its `4·2^lv` lanes (its bytes are buffered into the
next query, V1's `fsLensAux`) and is not an event; an opening is laid by CC's `openStride` geometry (no
lanes here). WP NODE's `laneChk_P17` checks these lane counts against the plan of `sched6 P17`. Caps,
openings and positions do not occur in the Keccak phases. -/
def layItems : List Item → ℕ → List LEv
  | [], _ => []
  | .E n :: its, a => (List.range n).map (fun i ↦ LEv.e (a + 2 * i)) ++ layItems its (a + 2 * n)
  | .K n :: its, a => (List.range n).map (fun i ↦ LEv.k (a + i)) ++ layItems its (a + n)
  | .G g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++ layItems its (a + 10)
  | .D n :: its, a => (List.range n).map (fun i ↦ LEv.d (a + 9 * i) 0) ++ layItems its (a + 9 * n)
  | .B :: its, a => [LEv.d a 0] ++ layItems its (a + 9)
  | .pos i g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++
      ((List.range (posD i)).map (fun j ↦ LEv.d (a + 10 + 9 * j) 0) ++ layItems its (a + 10 + 9 * posD i))
  | .cap i :: its, a => layItems its (a + capL i)
  | .open _ :: its, a => layItems its a

/-- The lane after the items (the next `buf`). -/
def layEnd : List Item → ℕ → ℕ
  | [], a => a
  | .E n :: its, a => layEnd its (a + 2 * n)
  | .K n :: its, a => layEnd its (a + n)
  | .G _ :: its, a => layEnd its (a + 10)
  | .D n :: its, a => layEnd its (a + 9 * n)
  | .B :: its, a => layEnd its (a + 9)
  | .pos i _ :: its, a => layEnd its (a + 10 + 9 * posD i)
  | .cap i :: its, a => layEnd its (a + capL i)
  | .open _ :: its, a => layEnd its a

/-- A `K` cell's word in the DSL's field. -/
def lk (M : Mem) (a : ℕ) : K := FK.toBF64 (M.k a)

/-- A `K`-typed cell's word. -/
def kv (M : Mem) (x : Cell) : K := FK.toBF64 (x.val M).c₀

/-- An `E2` operand's value in the DSL's field. -/
def ev2 (M : Mem) (x : C2) : E2 := FE2.toE2 (x.val M)

/-- **One event matches its slot**: the observables of the event are the stream lanes. -/
def EvM (M : Mem) : LEv → Ev → Prop
  | .e a, .read x => e2OfE x = ev2 M (ld2 a)
  | .k a, .read x => x.limb 0 = lk M a
  | .d a _, .sample x => x.limb 0 = lk M a ∧ x.limb 1 = lk M (a + 1) ∧ x.limb 2 = lk M (a + 2)
  | _, _ => False

/-- **The events match the slots**, one for one, in order. -/
def EvMatch (M : Mem) (lay : List LEv) (evs : List Ev) : Prop := List.Forall₂ (EvM M) lay evs

/-- **Every ground draw of the slots passes its grind** on its PoW lane (`< 2^(64−g)`). -/
def PowLay (M : Mem) (lay : List LEv) : Prop :=
  ∀ a g, LEv.d a g ∈ lay → kToNat (lk M (a + 2)) < 2 ^ (64 - g)

/-- **A HAR**: with the gate on, where the gadget's rows and assertions hold, every matching event
list with passing grinds makes the program return, and the outputs are represented. -/
def Har {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) : Prop :=
  ∀ (c : Ctx) (M : Mem), gate.val M = 1 → HsA c M g fun o ↦
    PowLay M lay → ∀ evs, EvMatch M lay evs → ∃ out, prog.after evs = some (.ret out) ∧ Rep M o out

/-! ## The phases' items (WP-S's lists at `κ`) -/

/-- The tree batch's items for `2^κ` rows (zero-midstate `16:1` RMFE `D = 24, S = 1`): `P18.treePart` at `κ, layers=24`. -/
def treeItems (κ : ℕ) : List Item :=
  Shape.treePart { P18 with logN := κ - 1, κ := κ, layers := 24, treeTape := true }

/-- **§T, the sponge caller** (frozen by CB): `h` ground draws `G(1)`, the 25 output scalars. -/
def spCallerItems (h : ℕ) : List Item := rep h [.G 1] ++ [.E 25]

/-- **§T, the sponge link** (frozen by CB): `hk + 5` ground draws `G(1)`, `hk` plain rounds
`R(2, 2)`, the four values `E(4)` (season 1's `ksLinkProgE2`). -/
def linkItems (hk : ℕ) : List Item := rep (hk + 5) [.G 1] ++ rep hk (rnd 2 2) ++ [.E 4]

/-- The tree items at the node's shape `P17` are WP-S's. -/
theorem treeItems_P17 : treeItems 18 = P17.treePart := rfl

end Lvm6.QK

namespace Lvm6.KB

open Lvm6 (Item rep rnd)

/-- One unpacked multi-segment layer's items (`κ + 3` instance+segment rounds, 11 position rounds). -/
def layerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 3, .G 2]

/-- Multi-segment head items: `G(4) D(7)`, `c_st`, 3 unpacked layers, 8 slot rounds, `c_out`. -/
def headCoreItemsB (κ : ℕ) : List Item :=
  [.G 4, .D 7] ++ ([.E 1] ++ (rep 3 (layerItemsB κ) ++ (rep 8 (rnd 2 2) ++ [.E 1])))

/-- Unpacked multi-segment sponge core items: head + 8 slot rounds + 64 slices. -/
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ rep 8 (rnd 2 2) ++ [.E 64]

/-- Multi-segment sponge caller + core items (`h` instance coords + 25 outputs + core). -/
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ [.E 25] ++ coreItemsB h

theorem layerItemsB_eq (κ : ℕ) : layerItemsB κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])) := by
  simp only [layerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    rep h [.G 1] ++ ([.E 25] ++ (headCoreItemsB h ++ (rep 8 (rnd 2 2) ++ [.E 64]))) := by
  simp only [spItemsB, coreItemsB, headCoreItemsB, List.append_assoc, List.cons_append, List.nil_append]

end Lvm6.KB

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-- The multi-segment sponge items at `P17` (caller + core + link) match `P17.spongePart`. -/
theorem spItemsB_P17 : Lvm6.KB.spItemsB 12 ++ linkItems 12 = P17.spongePart := by decide +kernel

/-! ## What the gadgets hand on -/

/-- **The tree gadget's outputs** (zero-midstate `D = 24, S = 1`): `δ` (`K` cells), `ρ`, `D⁰ D¹`,
`u`, the slice point (`κ + 4` coords) and the 64 slices. -/
structure TreeOutC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  pt : List C2
  s : List C2

/-- The tree gadget's cells represent the program's output. -/
def TreeRep (M : Mem) (o : TreeOutC) (out : Lvm6.K.TreeOut) : Prop :=
  o.δ.map (kv M) = out.δ ∧ o.ρ.map (ev2 M) = out.ρ ∧ o.dd.map (ev2 M) = out.dd ∧
    ev2 M o.u = out.u ∧ o.pt.map (ev2 M) = out.en.pt ∧ o.s.map (ev2 M) = out.en.s

/-- **The sponge caller gadget's outputs**: `r`, the 25 output scalars, the middle opening's point
and word, the slice point and the slices (what `SpongeClaims` reads). -/
structure SpOutC where
  r : List C2
  v : List C2
  ϱm : List C2
  cout : C2
  pt : List C2
  s : List C2

/-- The sponge caller gadget's cells represent the program's output. -/
def SpRep (M : Mem) (o : SpOutC) (out : SpOut) : Prop :=
  o.r.map (ev2 M) = out.1 ∧ o.v.map (ev2 M) = out.2.1 ∧ o.ϱm.map (ev2 M) = out.2.2.1.ϱm ∧
    ev2 M o.cout = out.2.2.1.cout ∧ o.pt.map (ev2 M) = out.2.2.2.pt ∧ o.s.map (ev2 M) = out.2.2.2.s

/-- **The sponge link gadget's outputs**: the `hk + 5` challenges, the shift point and final
claim, the four values `Y, in, M, X` (what `KsClaimsE2` reads). -/
structure LinkOutC where
  kchal : List C2
  shift : List C2
  final : C2
  vals : List C2

/-- The link gadget's cells represent the program's output. -/
def LinkRep (M : Mem) (o : LinkOutC) (out : List E2 × (List E2 × E2) × List E2) : Prop :=
  o.kchal.map (ev2 M) = out.1 ∧ o.shift.map (ev2 M) = out.2.1.1 ∧ ev2 M o.final = out.2.1.2 ∧
    o.vals.map (ev2 M) = out.2.2

/-! ## The frozen HAR statements -/

/-- **CB-1, the tree batch** (statement): the generator `G κ a gate` (lanes from `a`, gated by
`gate`) re-executes `treeProg κ` on the stream laid out by `treeItems κ`. -/
def TreeHarStmt (G : ℕ → ℕ → Cell → BM TreeOutC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell),
    Har gate (G κ a gate) (treeProg κ) (layItems (treeItems κ) a) TreeRep

/-- **CB-2 multi-segment (`D = 3, S = 8`), the sponge caller** (statement):
`G h a gate` re-executes `KB.spCaller6Multi h` on `KB.spItemsB h`. -/
def SpHarMultiStmt (G : ℕ → ℕ → Cell → BM SpOutC) : Prop :=
  ∀ h, 5 ≤ h → ∀ (a : ℕ) (gate : Cell),
    Har gate (G h a gate) (Lvm6.KB.spCaller6Multi h) (layItems (Lvm6.KB.spItemsB h) a) SpRep

/-- **CB-3, the sponge link** (statement): `G hk xl B K a gate` re-executes season 1's
`ksLinkProgE2 hk xl rows` with `rows = [1, B) ∪ [K + 1, K + 32)` (`rowsBK B K`). -/
def LinkHarStmt (G : ℕ → ℕ → ℕ → ℕ → ℕ → Cell → BM LinkOutC) : Prop :=
  ∀ (hk xl B K : ℕ), B - 1 < 2 ^ hk → K + 31 < 2 ^ hk → ∀ (a : ℕ) (gate : Cell),
    Har gate (G hk xl B K a gate) (ksLinkProgE2 hk xl (rowsBK B K)) (layItems (linkItems hk) a)
      LinkRep

end Lvm6.QK

end ScopeLvm6QKStmt

section ScopeLvm6VTwS
-- New for lvm6 (Strike 2B): shared `fE2Samples`, `coreD`, `spD` used by `Lvm6KMultiTw` and `Lvm6VTwR`.


set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- Fast `e2Samples g n`. -/
def fE2Samples (g : ℕ) : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fE2Sample g) fun x => VF.bind (fE2Samples g n) fun xs => VF.pure (x :: xs)

theorem tw_e2Samples (g : ℕ) : ∀ n, TwinF (List.map FE2.toE2) (e2Samples g n) (fE2Samples g n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => e2Samples g n >>= fun xs => pure (x :: xs)) (tw_e2Sample g) fun x =>
      tw_bind (tw_e2Samples g n) fun xs => tw_pure rfl

/-- The decoding of the multi-segment sponge core's value. -/
def coreD (r : HeadOutF × EndOutF) : Lvm6.K.HeadOut × Lvm6.K.EndOut := (r.1.dec, r.2.dec)

/-- The decoding of the multi-segment sponge caller's value. -/
def spD (r : List FE2 × List FE2 × (HeadOutF × EndOutF)) : Lvm6.K.SpOut :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreD r.2.2)

end Lvm6.V

end ScopeLvm6VTwS

section ScopeLvm6PhBTyWire
-- Shape B wiring over `Q_two = Q0 ⊕ Q1` (`M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words, `W = h31` `E(13)`).



set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire wBatchE wGE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE mleYE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE)
open Lvm6.Q2 (entsTwo copyB)
open Finset
open scoped ENNReal

/-- Number of `W = h31` `Subfield32` bit planes (`8` Copy 0 `P17` + `5` Copy 1 `Pure-Leaf_16` = `13`). -/
abbrev nWPlanes : ℕ := 13

/-! ## The wiring algebra for an entry list -/

section ES

variable (es : List EntT) (xv : ℕ)

/-- An entry's coefficient in `E2`. -/
def cE (e : EntT) : E2 := FE2.toE2 e.c

/-- Value `k` (`A`, `B`, `C = D + W`) at `r_x`, as an entry sum. -/
def valsES (zw : ℕ → E2) (rx : List E2) (k : ℕ) : E2 :=
  (es.map fun e ↦ if inOE k e.o then eqAtF rx e.x * (cE e * zw e.y) else 0).sum

/-- The three values `A`, `B`, `C = D + W` at `r_x`, as entry sums. -/
def vals3ES (zw : ℕ → E2) (rx : List E2) : List E2 := [valsES es zw rx 0, valsES es zw rx 1, valsES es zw rx 2]

/-- Matrix `o`'s extension at `(r_x, r_y)`. -/
def matMleES (o : ℕ) (rxy : List E2) : E2 :=
  ((es.filter fun e ↦ e.o == o).map fun e ↦ cE e * eqAtF rxy (e.x + 2 ^ xv * e.y)).sum

/-- The four matrices batched by `γ` at `(r_x, pt)`. -/
def wireMES (γ : E2) (rx pt : List E2) : E2 :=
  (es.map fun e ↦ γ ^ kE e.o * (cE e * eqAtF (rx ++ pt) (e.x + 2 ^ xv * e.y))).sum

/-- The wiring's summand. -/
def wireGES (zw : ℕ → E2) (γ : E2) (rx pt : List E2) : E2 := wireMES es xv γ rx pt * mleYE pt zw

theorem polyLEF_wireGES (zw : ℕ → E2) (γ : E2) (rx pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGES es xv zw γ rx (pre ++ x :: post) := by
  refine PolyLEF.mul ?_ (polyLEF_mleYE pre post zw)
  refine polyLEF_listSumE 1 _ _ fun e _ ↦ PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _
  have := polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xv * e.y)
  simpa only [List.append_assoc] using this

/-- **The wiring's start**: the cube sum of the summand is the batch of the three values. -/
theorem wire_nil_ES (zw : ℕ → E2) (γ : E2) (n : ℕ)
    (hfit : ∀ e ∈ es, e.o < 4 ∧ e.x < 2 ^ xv ∧ e.y < 2 ^ n) {rx : List E2} (hrx : rx.length = xv) :
    tCubeSumF n (wireGES es xv zw γ rx) [] = wBatchE γ (vals3ES es zw rx) := by
  have hy : ∀ e ∈ es, e.y < 2 ^ n := fun e he ↦ (hfit e he).2.2
  have hb : wBatchE γ (vals3ES es zw rx) =
      (es.map fun e ↦ γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y))).sum := by
    rw [wBatchE_eq, ← sum_k_collapseE es (fun e he ↦ (hfit e he).1) γ]
    simp [vals3ES, valsES, Finset.sum_range_succ]
  rw [tCubeSumF_nil, hb]
  have hpt : ∀ u < 2 ^ n, ∀ e ∈ es,
      eqAtF (rx ++ bitsF u n) (e.x + 2 ^ xv * e.y) = eqAtF rx e.x * (if e.y = u then 1 else 0) :=
    fun u hu e he ↦ by
      have hx := (hfit e he).2.1
      rw [eqAtF_append, eqAtF_mod rx, hrx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, eqAtF_bitsF_lt hu (hy e he)]
  have hmle : ∀ u < 2 ^ n, mleYE (bitsF u n) zw = zw u := fun u hu ↦ by
    rw [mleYE, bitsF_length]
    exact sum_eqAtF_bitsF hu _
  have hu : ∀ u ∈ range (2 ^ n), wireGES es xv zw γ rx (bitsF u n) =
      (es.map fun e ↦ if e.y = u then γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y)) else 0).sum := fun u hu ↦ by
    have hu' := Finset.mem_range.mp hu
    rw [wireGES, wireMES, hmle u hu', ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [hpt u hu' e he]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.sum_congr rfl hu]
  exact sum_pos_collapseE es EntT.y (2 ^ n) hy _

/-- **The batched matrices are the four matrix values batched**, when they are true. -/
theorem wireMES_vs (hes : ∀ e ∈ es, e.o < 4) (γ : E2) (rx ry vs : List E2)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES es xv o (rx ++ ry)) : wireMES es xv γ rx ry = wGE γ vs := by
  rw [wGE_eq, Finset.sum_congr rfl fun o ho ↦ by
    rw [hV o (by simpa [selBitsE] using Finset.mem_range.mp ho)]]
  simp only [matMleES]
  rw [sum_sel_filterE (fun o ↦ γ ^ kE o) _ _ hes]
  rfl

end ES

/-! ## At `Q_two = Q0 ⊕ Q1` -/

/-- **The combined word function**: word `y'` of copy `y' / 2^21`. -/
def z2 (zz : ℕ → ℕ → FK) (y : ℕ) : FK := zz (y / 2 ^ yVars) (y % 2 ^ yVars)

theorem entsTwo_fit (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) :
    ∀ e ∈ entsTwo (entsE Q0 lay0) (entsE Q1 lay1), e.o < 4 ∧ e.x < 2 ^ xVars2 ∧ e.y < 2 ^ (yVars + 1) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := entsE_fit Q0 lay0 h0 e he
    refine ⟨this.1, ?_, ?_⟩
    · have := this.2.1; rw [xVars2, pow_succ]; omega
    · have := this.2.2; rw [pow_succ]; omega
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have := entsE_fit Q1 lay1 h1 e₀ he₀
    refine ⟨this.1, ?_, ?_⟩
    · have hx := this.2.1
      show e₀.x + 2 ^ xVars < 2 ^ (xVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hx _) (by rw [← mul_two, ← pow_succ])
    · have hy := this.2.2
      show e₀.y + 2 ^ yVars < 2 ^ (yVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hy _) (by rw [← mul_two, ← pow_succ])

/-- **The entry-sum values at `Q_two` are the zerocheck's** (`vals3Q2`). -/
theorem valsES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx : List E2) (hrx : rx.length = xVars2) :
    valsES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx k = mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  have hR : mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) =
      (∑ x ∈ range (2 ^ xVars), eqAtF rx x * colE Q0 lay0 (zz 0) k x) +
        ∑ x ∈ range (2 ^ xVars), eqAtF rx (x + 2 ^ xVars) * colE Q1 lay1 (zz 1) k x := by
    rw [mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx']; rfl
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx']; rfl
  have hcol0 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q0 lay0 (zz 0) k x =
      ((entsE Q0 lay0).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 0) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q1 lay1 (zz 1) k x =
      ((entsE Q1 lay1).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 1) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0 (fun x ↦ eqAtF rx x), hcol1 (fun x ↦ eqAtF rx (x + 2 ^ xVars))]
  unfold valsES entsTwo
  rw [List.map_append, List.sum_append, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit0 e he).2.2
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit1 e he).2.2
    simp only [Function.comp_apply, copyB, cE, Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy, zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    try rfl

theorem vals3ES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (rx : List E2)
    (hrx : rx.length = xVars2) :
    vals3ES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx = vals3Q2 Q0 lay0 Q1 lay1 zz rx := by
  simp only [vals3ES, vals3Q2, valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx hrx]

/-! ## The wiring sumcheck over `Q_two` -/

/-- **The wiring over `Q_two` without its final check** (no `vs`): `γ`, 22 plain rounds,
and `E(13)` `W = h31` bit-plane claims. Returns `(γ, (r_y ‖ t_y, end value), wSlices)`. -/
def wireSumQ2 (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × List E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate (yVars + 1) none) >>= fun rf ↦
    e2Reads nWPlanes >>= fun ws ↦ pure (γ, rf, ws)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the wiring sumcheck over `Q_two` for a candidate. -/
def WireEndQ2 (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx ry

/-- **The wiring sumcheck over `Q_two`**: from doom of "the three values are true at `r_x`" to doom of
"the end value is the summand at `(r_x, r_y)`"; lead `0`. -/
noncomputable def wireSumSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx v : List E2) :
    Spec (wireSumQ2 v)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.length = nWPlanes ∧
        Doomed C (fun q ↦ WireEndQ2 Q0 lay0 Q1 lay1 zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx ∧ R q)
      (fun γ q ↦ wBatchE γ v =
        tCubeSumF (yVars + 1) (wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
          rw [h.2.1, wire_nil_ES _ _ _ _ _ (entsTwo_fit Q0 lay0 Q1 lay1 h0 h1) hz.1,
            vals3ES_Two Q0 lay0 Q1 lay1 h0 h1 _ rx hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1)
        (wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars + 1 then
      ((e2ReadsSpec hst (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
          (wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) ([] ++ rf.1) ∧ R q)
          hT (nWPlanes - 1)).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ws ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.length = nWPlanes ∧
          Doomed C (fun q ↦ WireEndQ2 Q0 lay0 Q1 lay1 zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, ws)).mono
        (fun _ hp ↦ ⟨hry, hp.1, Doomed.mono hp.2 fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

end Lvm6.PhB

end ScopeLvm6PhBTyWire

section ScopeLvm6Fold3
-- Shape B accumulator check (`Phi_two`, zero `p_B`, zero `y_B`, zero `vs`, zero `κ`):
-- V checks `Φ_{Q0}(a) = y_A` directly (deterministic, zero soundness error). The wiring's own 4-matrix
-- batch is evaluated directly via `fac0·phiG4E Q0 + fac1·phiG4E Q1` (`phiFast6G` / `phiFastLeafG`).



set_option autoImplicit false

namespace Lvm6.Fold3

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (PhiQE)
open scoped ENNReal

variable (Q0 : Program) (lay0 : Lay) (yA : E2) (a : List E2)

/-- **The direct accumulator check** (zero `p_B`, zero `vs`, zero `κ`): requires `Φ_{Q0}(a) = y_A`. -/
def accProgB : VerifierProgram Unit :=
  VerifierProgram.require (PhiQE Q0 lay0 a = yA) >>= fun _ ↦ pure ()

/-- **Accumulator claim holds**: `Φ_{Q0}(a) = y_A`. -/
def GoodB : Prop := PhiQE Q0 lay0 a = yA

variable {Q0 lay0 yA a} {εmax : ℝ≥0∞}

open Classical in
/-- **The direct check's specification**: from `¬GoodB ∨ M` to `M`, with zero random challenges and zero error. -/
noncomputable def accSpecB (M : List Ev → Prop) :
    Spec (accProgB Q0 lay0 yA a)
      (fun h ↦ ¬ GoodB Q0 lay0 yA a ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  (Spec.require (Pre := fun h ↦ ¬ GoodB Q0 lay0 yA a ∨ M h) (Post := fun _ h ↦ M h)
    (c := PhiQE Q0 lay0 a = yA) fun _ hp hc ↦ hp.resolve_left (not_not.mpr hc)).bind' fun _ ↦
    Spec.ret (Post := fun _ h ↦ M h) ()

end Lvm6.Fold3

end ScopeLvm6Fold3

section ScopeLvm6AsmProg
-- New for lvm6 (WP ASM): the composed verifier program `prog6` (FORMAT6 v2.4 order) and its schedule.






/-!
# The composed verifier program `prog6`

BLUEPRINT v3 §5 (T5, T7); FORMAT6 v2.4 §6. The certified scheme is `schemeOf prog6`
(`Lvm6Stmt`: V1's `V.schemeP` with the interactive program `prog6`).

* **`Phases`**: the phase programs, typed as WP S's phase statements (`Lvm6StmtPhase`):
  commitment (§6.1, claim 0), tree batch (§6.2), sponge batch (§6.3: caller, core, link), typed
  phases and mini-bus (§6.4), ring switching and stack batch (§6.5), opening (§6.6).
* **`prog6 Φ sh vk x`**: the phases in FORMAT6 order on the header view `hdrView sh x`; the stacked
  claims passed to §6.5 are claim 0, the tree's, the sponge's and the typed claims, in that order
  (the ring phase places its two ring claims, FORMAT6 §6.5); before §6.5, **`batchJ`** rejects more
  than `J₀` stacked claims (RV3 M2, WP S's `Stmt.ringSpec6` hypothesis).
* **`Follows p os`**: every path of `p` performs the transcript operations `os` in order (a read, a
  draw, a cap of `2^ht` rows of `w` words, an opening of commitment `i`), up to a rejection; no
  `grind` node. `opsOf L items` is V1's schedule walk read as operations (`Prims.walk`).
* **`prog6_sched`**: if every phase follows its part of `sched6 sh`, then `prog6 Φ sh vk x` follows
  `sched6 sh`, for every shape (so `P18` too). By construction: `sched6` is the concatenation of
  the parts and `Follows` composes through `bind` (`Follows.bind`).
* **`prog6_noGrind`**: a following program has no `grind` node (`kcert6`'s `hng`).
* **`commit6`**: §6.1 as a program (`CAP(0)`, `B`, `G(g_ood[0]) D(M−1)`, `E(1)`; claim 0 is
  `q̃(z₀) = y₀`), with `commit6_follows`. The tree phase is WP K2's `treeProgS6` (`treeProgS29` with
  `Shape.treePart`'s four constants checked; `Lvm6KS6`: `treeSpecS6`, `treeProgS6_follows`); the
  sponge phase is WP SPH's `SP.spongePhase6` (`Lvm6SpPhase`: `spongeSpecS6`, `spongePhase6_follows`,
  `spongePhase6_noCommit`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V
open LeanVM.Protocol.EndToEnd.Front (Doomed)

/-! ## Transcript operations and `Follows` -/

/-- A transcript operation of the compiled verifier. -/
inductive Op
  /-- One read (its width is the scheme's, by position). -/
  | rd
  /-- One draw. -/
  | smp
  /-- A cap of `2^ht` rows of `w` words. -/
  | cap (ht w : ℕ)
  /-- The openings of commitment `i`. -/
  | opn (i : ℕ)
  deriving DecidableEq

/-- V1's schedule primitives read as operation lists. -/
def PO : V.Prims (List Op) where
  skip := []
  seq := (· ++ ·)
  rd _ := [.rd]
  draw _ _ := [.smp]
  cap ht w := [.cap ht w]
  reset := []
  opn i := [.opn i]

/-- **The operations of a schedule** (V1's walk, `PO`). -/
def opsOf (L : List V.Lev) (s : List V.Item) : List Op := PO.walk L s

theorem opsOf_nil (L : List V.Lev) : opsOf L [] = [] := rfl

theorem opsOf_append (L : List V.Lev) (s t : List V.Item) :
    opsOf L (s ++ t) = opsOf L s ++ opsOf L t := by
  induction s with
  | nil => rfl
  | cons it s ih =>
    show PO.item L it ++ opsOf L (s ++ t) = (PO.item L it ++ opsOf L s) ++ opsOf L t
    rw [ih, List.append_assoc]

theorem po_rep (o : Op) : ∀ m, PO.rep [o] m = List.replicate m o
  | 0 => rfl
  | m + 1 => by
    show [o] ++ PO.rep [o] m = o :: List.replicate m o
    rw [po_rep o m]; rfl

theorem po_rep_draw (c : ℕ → Bool) (u : List ℕ → ℕ → List ℕ) (m : ℕ) :
    PO.rep (PO.draw c u) m = List.replicate m .smp := po_rep .smp m

theorem po_rep_rd (w m : ℕ) : PO.rep (PO.rd w) m = List.replicate m .rd := po_rep .rd m

/-- **`p` follows `os`**: every path performs the operations `os` in order (or rejects). -/
def Follows {α : Type} : VerifierProgram α → List Op → Prop
  | .ret _, os => os = []
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, Follows (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, Follows (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ Follows k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, Follows (k r) os.tail

section Follows

variable {α β : Type}

theorem Follows.bind {p : VerifierProgram α} {f : α → VerifierProgram β} {o₁ o₂ : List Op}
    (hp : Follows p o₁) (hf : ∀ a, Follows (f a) o₂) : Follows (p.bind f) (o₁ ++ o₂) := by
  induction p generalizing o₁ with
  | ret a =>
    have h : o₁ = [] := hp
    subst h; exact hf a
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

theorem Follows.bind' {p : VerifierProgram α} {f : α → VerifierProgram β} {o₁ o₂ : List Op}
    (hp : Follows p o₁) (hf : ∀ a, Follows (f a) o₂) : Follows (p >>= f) (o₁ ++ o₂) :=
  Follows.bind hp hf

/-- A following program asks no proof of work in the language. -/
theorem Follows.noGrind : ∀ {p : VerifierProgram α} {os : List Op}, Follows p os → p.NoGrind
  | .ret _, _, _ => trivial
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => fun x ↦ (h.2 x).noGrind
  | .sample _, _, h => fun c ↦ (h.2 c).noGrind
  | .commit _ _ _, _, h => h.2.noGrind
  | .query _ _ _, _, h => fun r ↦ (h.2 r).noGrind

theorem follows_require (c : Prop) [Decidable c] : Follows (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require; split <;> trivial

theorem follows_drawN {f : List E → VerifierProgram α} {o : List Op}
    (hf : ∀ cs, Follows (f cs) o) : ∀ n, Follows (drawN n f) (List.replicate n .smp ++ o)
  | 0 => hf []
  | n + 1 => ⟨rfl, fun c ↦ follows_drawN (f := fun cs ↦ f (c :: cs)) (fun cs ↦ hf _) n⟩

/-- F1's group `G(g) D(k)`: a read, then `k + 1` draws. -/
theorem follows_grp6 (g k : ℕ) :
    Follows (grp6 g k) (.rd :: List.replicate (k + 1) .smp) := by
  refine ⟨rfl, fun _ ↦ ⟨rfl, fun c ↦ ?_⟩⟩
  show Follows (if powOK g c then _ else _) _
  split
  · simpa using follows_drawN (f := fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o := []) (fun _ ↦ rfl) k
  · trivial

end Follows

/-! ## The phases and the composed program -/

/-- **The phase programs**, typed as WP S's phase statements. -/
structure Phases where
  /-- §6.1: the stack's cap, a bind, the OOD point, the value; claim 0. -/
  commit : Shape → VerifierProgram StackClaim6
  /-- §6.2: the tree batch (WP K2's `treeProgS6`). -/
  tree : Shape → Hdr → VerifierProgram TreeOut
  /-- §6.3: the sponge caller, core and link; the sponge block's slices and claims 16–45. -/
  sponge : Shape → Hdr → VerifierProgram TreeOut
  /-- §6.4: the typed phases and the mini-bus; claims 46–52. -/
  typed : Shape → Hdr → VerifierProgram (List StackClaim6)
  /-- §6.5: ring switching of the slice sets and the stack batch (`B`, `G(17) D(32)`). -/
  ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6
  /-- §6.6: the opening of the batched claim. -/
  whir : Shape → StackClaim6 → VerifierProgram Bool

variable (Φ : Phases)

/-- **§6.5 with the `J₀` bound**: at most `J₀` stacked claims (slice sets and stack claims), then
the ring phase. -/
def batchJ (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (sl.length + st.length ≤ sh.J₀) >>= fun _ ↦ Φ.ring sh sl st

/-- The stacked claims of §6.5 (FORMAT6 order, ring claims aside): claim 0, the tree's, the
sponge's, the typed ones. -/
def stackedOf (c0 : StackClaim6) (t s : TreeOut) (ty : List StackClaim6) : List StackClaim6 :=
  c0 :: (t.claims ++ (s.claims ++ ty))

/-- The program after the commitment (§6.2–§6.6) on a header view. -/
def rest6 (sh : Shape) (x : Hdr) (c0 : StackClaim6) : VerifierProgram Bool :=
  Φ.tree sh x >>= fun t ↦ Φ.sponge sh x >>= fun s ↦ Φ.typed sh x >>= fun ty ↦
    batchJ Φ sh [t.slices, s.slices] (stackedOf c0 t s ty) >>= fun cl ↦ Φ.whir sh cl

/-- **The composed verifier program** of header bytes `x` (FORMAT6 v2.4 §6 order). -/
def prog6 (sh : Shape) (_vk : Digest) (x : List UInt8) : VerifierProgram Bool :=
  Φ.commit sh >>= fun c0 ↦ rest6 Φ sh (hdrView sh x) c0

/-! ## The schedule -/

/-- **Each phase follows its part of `sched6 sh`.** -/
structure PhasesFollow (sh : Shape) : Prop where
  commit : Follows (Φ.commit sh) (opsOf sh.levs sh.commitPart)
  tree : ∀ x, Follows (Φ.tree sh x) (opsOf sh.levs sh.treePart)
  sponge : ∀ x, Follows (Φ.sponge sh x) (opsOf sh.levs sh.spongePart)
  typed : ∀ x, Follows (Φ.typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus))
  ring : ∀ sl st, Follows (Φ.ring sh sl st) (opsOf sh.levs sh.ringPart)
  whir : ∀ cl, Follows (Φ.whir sh cl) (opsOf sh.levs sh.openPart)

theorem sched6_split (sh : Shape) : opsOf sh.levs (sched6 sh) =
    opsOf sh.levs sh.commitPart ++ (opsOf sh.levs sh.treePart ++ (opsOf sh.levs sh.spongePart ++
      (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus) ++ (opsOf sh.levs sh.ringPart ++
        opsOf sh.levs sh.openPart)))) := by
  simp only [sched6, opsOf_append, List.append_assoc]

/-- **`prog6_sched`**: the composed program follows `sched6 sh` (FORMAT6 §6), by construction. -/
theorem prog6_sched {sh : Shape} (h : PhasesFollow Φ sh) (vk : Digest) (x : List UInt8) :
    Follows (prog6 Φ sh vk x) (opsOf sh.levs (sched6 sh)) := by
  rw [sched6_split]
  refine Follows.bind' h.commit fun c0 ↦ Follows.bind' (h.tree _) fun t ↦
    Follows.bind' (h.sponge _) fun s ↦ Follows.bind' (h.typed _) fun ty ↦
      Follows.bind' (Follows.bind' (o₁ := []) (o₂ := opsOf sh.levs sh.ringPart)
        (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl

/-- **`prog6_noGrind`** (`kcert6`'s `hng`). -/
theorem prog6_noGrind {sh : Shape} (h : PhasesFollow Φ sh) (vk : Digest) (x : List UInt8) :
    (prog6 Φ sh vk x).NoGrind :=
  (prog6_sched Φ h vk x).noGrind

/-! ## §6.1 and §6.2 as programs -/

/-- **§6.1**: `CAP(0)` (level 0: `2^ht` rows of `rowW 0` words), `B`, `G(g_ood[0]) D(M−1)` →
`z₀ ∈ E^M`, `E(1)` → `y₀`; claim 0 is `q̃(z₀) = y₀`. -/
def commit6 (sh : Shape) : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (sh.lvl 0).gOod (sh.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

theorem commit6_follows (sh : Shape) : Follows (commit6 sh) (opsOf sh.levs sh.commitPart) := by
  have hops : opsOf sh.levs sh.commitPart = [.cap (sh.levs.getD 0 default).ht
      (sh.levs.getD 0 default).wd] ++ ([.smp] ++ ((.rd :: List.replicate (sh.M - 1 + 1) .smp) ++
        ([.rd] ++ []))) := by
    simp only [opsOf, Shape.commitPart, V.Prims.walk, V.Prims.item, po_rep_draw, po_rep_rd]
    simp [PO, List.replicate_succ]
  rw [hops]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The phases with the three programs fixed here**: §6.1 `commit6`, WP K2's `treeProgS6` and
WP SPH's `SP.spongePhase6` (§6.3: K1's caller and core, season 1's link, `SP.spS`); the typed, ring
and opening programs are the owners' (Y1/CD, RS, W1). -/
def phases6 (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) : Phases :=
  ⟨commit6, K.treeProgS6, SP.spongePhase6, typed, ring, whir⟩

end Lvm6

end ScopeLvm6AsmProg

section ScopeLvm6MultiaffSponge
-- New for lvm6 (WP MA): the sponge phase's claims are multiaffine (W1 F-3), WP SPH's `spongePhase6`.



/-!
# The sponge phase's claims are multiaffine

**`spongePhase6_ma`** is the unfolded body of WP ASM's `Stmt.spongeMA` at `SP.spongePhase6`: every
claim `spS` returns (`c_out`, the 25 tied lanes, `Y`, `in`, the stream `M`, `X`) is an `eqPt` claim
or a finite sum of scalar multiples of `eqPt` claims (`isMA_finsetSum`). The statement quantifies
over the members of the list, so it does not depend on the claims' order.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- The three parts of `IsMA (μ + 1) f`. -/
theorem IsMA.parts {μ : ℕ} {f : List E2 → E2} (h : IsMA (μ + 1) f) :
    (∀ t p, p.length = μ → f (t :: p) = (1 + t) * f (0 :: p) + t * f (1 :: p)) ∧
      IsMA μ (fun p ↦ f (0 :: p)) ∧ IsMA μ (fun p ↦ f (1 :: p)) := h

/-- A finite sum of multiaffine functions. -/
theorem isMA_finsetSum {ι : Type} (s : Finset ι) : ∀ {μ : ℕ} (F : ι → List E2 → E2),
    (∀ i ∈ s, IsMA μ (F i)) → IsMA μ (fun p ↦ ∑ i ∈ s, F i p)
  | 0, _, _ => trivial
  | μ + 1, F, h => by
    refine ⟨fun t p hp ↦ ?_, isMA_finsetSum s (fun i p ↦ F i (0 :: p)) fun i hi ↦
      (h i hi).parts.2.1, isMA_finsetSum s (fun i p ↦ F i (1 :: p)) fun i hi ↦ (h i hi).parts.2.2⟩
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).parts.1 t p hp

/-- **The sponge phase's claims are multiaffine** (`Stmt.spongeMA SP.spongePhase6`). -/
theorem spongePhase6_ma :
    ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (SP.spongePhase6 sh x) := by
  intro sh x
  unfold SP.spongePhase6
  split_ifs
  · unfold SP.spongeBody
    refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
    show ∀ c ∈ (SP.spS o lk).claims, c.Multiaffine sh.M
    intro c hc
    simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · trivial

end Lvm6

end ScopeLvm6MultiaffSponge

section ScopeLvm6PlaceSp
-- New for lvm6 (PORT17, package L2; P17-freeze §5 "not in any package": the sponge phase's placement). The sponge
-- phase's claims (`Lvm6SpProg`) read from the placement record (`Lvm6Place`); each equals the deployed definition
-- (`P17`) at `place17`, and `place18` gives the INT10 claims.



/-!
# The sponge phase's placement over `Place` (PORT17 L2)

`Lvm6SpProg` fixes (at `P17`) `SP` at slots 34–35 (`bitsF 17 5`), `Y` at `40·32 + ℓ` (11 bits), `SP`'s lanes at
`17·64 + ℓ`, the stream at `2^18·33` (24 bits) and `X` at `42·2^8 + ℓ` (14 bits). Here they are the record's:

* `SP`: selector `spSel` on `spSelBits` bits (`place17`: 17 on 5 bits, P17-freeze finding 4);
* `Y`, `SP`'s lanes: lane indices `yIdx + ℓ`, `spIdx + ℓ` on `M − yLog` bits (`place17`: `40·32`, `17·64`, 11 bits);
* the stream word `17x + ℓ` at `recOff` on `M` bits (`place17`: `33·2^18`, 24 bits);
* `X`: the first `xLog` coordinates of `ρ'`, lane index `xIdx + ℓ` on `M − xLog` bits (`place17`, fallback:
  `42·2^8`, 14 bits);
* the link's continuation rows at `B`, `K₁`, `K₂` (`place17`: `B = 3,217`).

`spongePhase6` itself is not restated: it reads `SpShapeOK sh` (`sh.M = 24 ∧ sh.spongePart = P18.spongePart`,
`P17`). Its generic form is `if SpShapeOK sh then spongeBodyP pl else fail` with the pin `sh.M = pl.M` (and
`pl.Fits sh`); `Lvm6SpPhase`'s proofs (`block25`, `claims_of_holds` at `bitsF 35 6`) are V1's.
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

variable (pl : Place)

/-- **The continuation rows of check L3**: `[1, B) ∪ [K₁+1, K₁+32) ∪ [K₂+1, K₂+32)`. -/
def contRowsP : List ℕ :=
  ((List.range (pl.B - 1)).map (· + 1) ++ (List.range 31).map (pl.K₁ + 1 + ·)) ++
    (List.range 31).map (pl.K₂ + 1 + ·)

/-- Claim 16: `sp̃(r, ϱm) = c_out` on `SP` (selector `spSel` on `spSelBits` bits). -/
def cOutP (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF pl.spSel pl.spSelBits) pt, o.2.2.1.cout)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (lane `yIdx + ℓ` of `2^yLog` words). -/
def cTiedP (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cYP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 0 0)

/-- Claim 43: `Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', lane ℓ) = in` (lane `spIdx + ℓ`). -/
def cInP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.spIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 1 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<split} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word `17x + ℓ`. -/
def cMP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range pl.split, eqAtF (lk.1.drop pl.yLog) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + pl.recOff) pl.M) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<xLog}) = X` (lane `xIdx + ℓ` of `2^xLog` words). -/
def cXP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop pl.yLog) l *
      eqPt (lk.2.1.1.take pl.xLog ++ bitsF (pl.xIdx + l) (pl.M - pl.xLog)) pt,
    lk.2.2.getD 3 0)

/-- **The sponge batch's output as `TreeOut`** (claims 16–45). -/
def spSP (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF pl.spSel pl.spSelBits, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutP pl o :: ((List.range 25).map (cTiedP pl o) ++ [cYP pl lk, cInP pl lk, cMP pl lk, cXP pl lk])⟩

/-- The multi-segment caller and core (`2^yLog` rows), the link (`xl = xLog`), the placement. -/
def spongeBodyP : VerifierProgram TreeOut :=
  KB.spCaller6Multi pl.yLog >>= fun o ↦ ksLinkProgE2 pl.yLog pl.xLog (contRowsP pl) >>= fun lk ↦ pure (spSP pl o lk)

/-! ## `place17` is today's sponge phase -/

theorem contRows6_eq : contRows6 = contRowsP place17 := rfl
theorem cOut_eq : cOut = cOutP place17 := rfl
theorem cTied_eq : cTied = cTiedP place17 := rfl
theorem cY_eq : cY = cYP place17 := rfl
theorem cIn_eq : cIn = cInP place17 := rfl
theorem cM_eq : cM = cMP place17 := rfl
theorem cX_eq : cX = cXP place17 := rfl
theorem spS_eq : spS = spSP place17 := rfl
theorem spongeBody_eq : spongeBody = spongeBodyP place17 := rfl

/-- **The `P17` Strike 2B constants** the sponge claims read. -/
theorem place17_sp : place17.spSel = 2 ∧ place17.spSelBits = 2 ∧ place17.yIdx = 736 ∧
    place17.spIdx = 512 ∧ place17.M - place17.yLog = 10 ∧ place17.recOff = 2 ^ 16 * 45 ∧ place17.M = 22 ∧
    place17.xLog = 10 ∧ place17.xIdx = 2848 ∧ place17.M - place17.xLog = 12 ∧ place17.yLog = 12 ∧
    contRowsP place17 = ((List.range (2954 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
      (List.range 31).map (3936 + 1 + ·) := by
  refine ⟨by decide, rfl, by decide, by decide, rfl, by decide, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- **The sponge phase serves `P17`** (`spongePhase6 P17` runs the body). -/
theorem spShapeOK_P17 : SpShapeOK P17 := by decide +kernel

end Lvm6.SP

end ScopeLvm6PlaceSp

section ScopeLvm6QKRun
-- New for lvm6 (WP CB). The `V` side of CB's HARs: a DSL program run on events read off the
-- stream lanes (`Runs`), its composition along `>>=`, and the reading primitives of FORMAT6 §6.


/-!
# Running a DSL program on the stream (`Runs`)

**`Runs M lay p P`**: with the grinds of the slots passing, every event list matching the slots
makes `p` return a value with `P`. `Har gate g prog lay Rep` is `HsA` of `Runs M lay prog (Rep M o)`
(`har_iff`). The calculus: `runs_bind` (along `>>=`, the slots appended), `runs_pure`,
`runs_mono`, and the primitives: `runs_e2Read(s)`, `runs_kRead(s)`, `runs_e2Sample` (a nonce slot
and a ground draw: the value is the answer's lanes 0–1, the grind holds by `PowLay`),
`runs_dDraw(s)`, `runs_gPoint`, `runs_e2Samples`. `layItems_append` splits the layout of a list of
items. `ev2_ld2`: the value of a stream scalar is its two lanes.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-! ## Layouts -/

theorem layItems_append : ∀ (l₁ l₂ : List Item) (a : ℕ),
    layItems (l₁ ++ l₂) a = layItems l₁ a ++ layItems l₂ (layEnd l₁ a)
  | [], _, _ => rfl
  | it :: its, l₂, a => by
    cases it <;> simp only [List.cons_append, layItems, layEnd, layItems_append its l₂,
      List.append_assoc]

theorem layEnd_append : ∀ (l₁ l₂ : List Item) (a : ℕ),
    layEnd (l₁ ++ l₂) a = layEnd l₂ (layEnd l₁ a)
  | [], _, _ => rfl
  | it :: its, l₂, a => by cases it <;> simp only [List.cons_append, layEnd, layEnd_append its l₂]

/-! ## Events -/

theorem evMatch_nil (M : Mem) : EvMatch M [] [] := List.Forall₂.nil

/-- A match of an appended layout splits. -/
theorem evMatch_append {M : Mem} : ∀ {l₁ l₂ : List LEv} {evs : List Ev},
    EvMatch M (l₁ ++ l₂) evs → ∃ e₁ e₂, evs = e₁ ++ e₂ ∧ EvMatch M l₁ e₁ ∧ EvMatch M l₂ e₂
  | [], _, evs, h => ⟨[], evs, rfl, List.Forall₂.nil, h⟩
  | x :: l₁, l₂, evs, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨e₁, e₂, rfl, h1, h2⟩ := evMatch_append hr
      exact ⟨_ :: e₁, e₂, rfl, List.Forall₂.cons hx h1, h2⟩

theorem powLay_append {M : Mem} {l₁ l₂ : List LEv} (h : PowLay M (l₁ ++ l₂)) :
    PowLay M l₁ ∧ PowLay M l₂ :=
  ⟨fun a g hm ↦ h a g (List.mem_append_left _ hm), fun a g hm ↦ h a g (List.mem_append_right _ hm)⟩

/-- The value of a stream scalar is its two lanes. -/
theorem ev2_ld2 (M : Mem) (a : ℕ) : ev2 M (ld2 a) = ⟨lk M a, lk M (a + 1)⟩ := rfl

/-! ## `Runs` -/

/-- **`p` runs on the slots `lay`** to a value with `P`. -/
def Runs {β : Type} (M : Mem) (lay : List LEv) (p : VerifierProgram β) (P : β → Prop) : Prop :=
  PowLay M lay → ∀ evs, EvMatch M lay evs → ∃ out, p.after evs = some (.ret out) ∧ P out

theorem har_iff {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) :
    Har gate g prog lay Rep ↔ ∀ c M, gate.val M = 1 → HsA c M g fun o ↦ Runs M lay prog (Rep M o) :=
  Iff.rfl

theorem runs_mono {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P Q : β → Prop}
    (h : Runs M lay p P) (hPQ : ∀ b, P b → Q b) : Runs M lay p Q := fun hp evs he ↦ by
  obtain ⟨out, h1, h2⟩ := h hp evs he
  exact ⟨out, h1, hPQ _ h2⟩

theorem runs_pure {β : Type} {M : Mem} {b : β} {P : β → Prop} (h : P b) :
    Runs M [] (pure b : VerifierProgram β) P := fun _ evs he ↦ by
  cases he
  exact ⟨b, rfl, h⟩

theorem runs_bind {β γ : Type} {M : Mem} {l₁ l₂ : List LEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hp : Runs M l₁ p P)
    (hf : ∀ b, P b → Runs M l₂ (f b) Q) : Runs M (l₁ ++ l₂) (p >>= f) Q := fun hpw evs he ↦ by
  obtain ⟨hw1, hw2⟩ := powLay_append hpw
  obtain ⟨e₁, e₂, rfl, h1, h2⟩ := evMatch_append he
  obtain ⟨b, hb, hPb⟩ := hp hw1 e₁ h1
  obtain ⟨out, ho, hQ⟩ := hf b hPb hw2 e₂ h2
  refine ⟨out, ?_, hQ⟩
  show (p.bind f).after (e₁ ++ e₂) = _
  rw [VerifierProgram.after_bind_append f hb e₂, ho]

/-- `runs_bind` with the slots given as one list. -/
theorem runs_bind' {β γ : Type} {M : Mem} {l₁ l₂ l : List LEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hl : l = l₁ ++ l₂)
    (hp : Runs M l₁ p P) (hf : ∀ b, P b → Runs M l₂ (f b) Q) : Runs M l (p >>= f) Q :=
  hl ▸ runs_bind hp hf

/-- A `require` that holds reads nothing. -/
theorem runs_require {M : Mem} {c : Prop} [Decidable c] (hc : c) :
    Runs M [] (VerifierProgram.require c) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [VerifierProgram.require, hc, VerifierProgram.after], trivial⟩

/-! ## Reading primitives -/

theorem runs_e2Read (M : Mem) (a : ℕ) : Runs M [.e a] e2Read (· = ev2 M (ld2 a)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨e2OfE x, rfl, hx⟩
    | _ => exact absurd hx (by simp [EvM])

theorem runs_kRead (M : Mem) (a : ℕ) : Runs M [.k a] kRead (· = lk M a) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨x.limb 0, rfl, hx⟩
    | _ => exact absurd hx (by simp [EvM])

theorem runs_dDraw (M : Mem) (a : ℕ) : Runs M [.d a 0] dDraw (· = ev2 M (ld2 a)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | sample x =>
      refine ⟨e2OfE x, rfl, ?_⟩
      obtain ⟨h0, h1, -⟩ := hx
      rw [ev2_ld2, e2OfE, h0, h1]
    | _ => exact absurd hx (by simp [EvM])

/-- **A ground draw**: the nonce slot, the answer; the grind holds on the PoW lane. -/
theorem runs_e2Sample (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    Runs M [.k a, .d (a + 1) g] (e2Sample g) (· = ev2 M (ld2 (a + 1))) := fun hpw evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr with
    | cons hy hr' =>
      cases hr'
      rename_i e1 e2
      cases e1 with
      | read n =>
        cases e2 with
        | sample x =>
          obtain ⟨h0, h1, h2⟩ := hy
          have hp : powOK g x := by
            rw [powOK_iff_lane2 hg, h2]
            exact hpw (a + 1) g (by simp)
          refine ⟨e2OfE x, ?_, by rw [ev2_ld2, e2OfE, h0, h1]⟩
          simp [e2Sample, VerifierProgram.after, VerifierProgram.readScalar,
            VerifierProgram.sampleChallenge, VerifierProgram.require, hp, bind,
            VerifierProgram.bind, pure]
        | _ => exact absurd hy (by simp [EvM])
      | _ => exact absurd hx (by simp [EvM])

/-! ## Lists of reads and draws -/

/-- The values of `n` stream scalars from lane `a` (2 lanes apart). -/
def scal (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 2 * i))

/-- The words of `n` lanes from `a`. -/
def words (M : Mem) (a n : ℕ) : List K := (List.range n).map fun i ↦ lk M (a + i)

/-- The values of `n` further draws from lane `a` (9 lanes apart). -/
def draws (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 9 * i))

theorem scal_succ (M : Mem) (a n : ℕ) : scal M a (n + 1) = ev2 M (ld2 a) :: scal M (a + 2) n := by
  simp only [scal, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega

theorem words_succ (M : Mem) (a n : ℕ) : words M a (n + 1) = lk M a :: words M (a + 1) n := by
  simp only [words, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega

theorem draws_succ (M : Mem) (a n : ℕ) : draws M a (n + 1) = ev2 M (ld2 a) :: draws M (a + 9) n := by
  simp only [draws, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega

theorem layE_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.e (a + 2 * i)) =
    LEv.e a :: (List.range n).map (fun i ↦ LEv.e (a + 2 + 2 * i)) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega

theorem layK_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.k (a + i)) =
    LEv.k a :: (List.range n).map (fun i ↦ LEv.k (a + 1 + i)) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega

theorem layD_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.d (a + 9 * i) 0) =
    LEv.d a 0 :: (List.range n).map (fun i ↦ LEv.d (a + 9 + 9 * i) 0) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega

theorem runs_e2Reads (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.e (a + 2 * i)) (e2Reads n) (· = scal M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layE_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_e2Read M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_e2Reads M n (a + 2)) fun xs hxs ↦ runs_pure ?_
    rw [scal_succ, hx, hxs]

theorem runs_kReads (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.k (a + i)) (kReads n) (· = words M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layK_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_kRead M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_kReads M n (a + 1)) fun xs hxs ↦ runs_pure ?_
    rw [words_succ, hx, hxs]

theorem runs_dDraws (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.d (a + 9 * i) 0) (dDraws n) (· = draws M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layD_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_dDraw M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_dDraws M n (a + 9)) fun xs hxs ↦ runs_pure ?_
    rw [draws_succ, hx, hxs]

/-- **A ground group with further draws** `G(g) D(n)`, laid from `a`. -/
theorem runs_gPoint (M : Mem) {g : ℕ} (hg : g ≤ 64) (n a : ℕ) :
    Runs M (layItems [.G g, .D n] a) (gPoint g n) (· = ev2 M (ld2 (a + 1)) :: draws M (a + 10) n) := by
  simp only [layItems, List.append_nil]
  exact runs_bind' (l₁ := [_, _]) rfl (runs_e2Sample M hg a) fun x hx ↦ runs_bind' (l₂ := [])
    (List.append_nil _).symm (runs_dDraws M n (a + 10)) fun xs hxs ↦ runs_pure (by rw [hx, hxs])

/-- The values of `n` ground draws `G(g)` from lane `a` (answers at `a + 1 + 10 i`). -/
def gdraws (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 1 + 10 * i))

theorem gdraws_succ (M : Mem) (a n : ℕ) :
    gdraws M a (n + 1) = ev2 M (ld2 (a + 1)) :: gdraws M (a + 10) n := by
  simp only [gdraws, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega

/-- **`n` ground draws** `G(g)` each, laid from `a`. -/
theorem runs_e2Samples (M : Mem) {g : ℕ} (hg : g ≤ 64) : ∀ (n a : ℕ),
    Runs M (layItems (rep n [.G g]) a) (e2Samples g n) (· = gdraws M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [show rep (n + 1) [V.Item.G g] = [V.Item.G g] ++ rep n [V.Item.G g] from rfl, layItems_append]
    refine runs_bind' (l₁ := [_, _]) (by simp [layItems, layEnd]) (runs_e2Sample M hg a)
      fun x hx ↦ runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Samples M hg n (a + 10))
        fun xs hxs ↦ runs_pure ?_
    rw [gdraws_succ, hx, hxs]

end Lvm6.QK

end ScopeLvm6QKRun

section ScopeLvm6WhirFollow
-- New for lvm6 (WP W1). The deployed opening follows its part of the schedule (ASM's `Follows`,
-- `PhasesFollow.whir`): `whirP cl` performs exactly the operations of `opsOf P17.levs
-- P17.openPart` (FORMAT6 v2.6 §6.6) in order, or rejects; hence no proof of work in the language.



/-!
# The opening follows §6.6 (W1)

* `follows_readF`, `follows_readFs`, `follows_roundP`, `follows_roundsP`, `follows_tailP`,
  `follows_sumP`, `follows_finP`: each piece of the program, over `chalE2`.
* `ladOps lad`: the operations of a ladder; `follows_ladP`.
* `follows_ladP_finE`: a final level (`finEOf`), for any row.
* **`whirP_follows`**: `Follows (whirP cl) (opsOf P17.levs P17.openPart)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm.E2V

theorem follows_readF : Follows (readF chalE2) [.rd] := ⟨rfl, fun _ ↦ rfl⟩

theorem follows_readFs : ∀ n, Follows (readFs chalE2 n) (List.replicate n .rd)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, show Op.rd :: List.replicate n Op.rd =
      [Op.rd] ++ (List.replicate n Op.rd ++ []) by simp]
    exact Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_readFs n) fun _ ↦ rfl

theorem follows_grp (g k : ℕ) : Follows (chalE2.grp g k) (.rd :: List.replicate (k + 1) .smp) :=
  follows_grp6 g k

/-- A fold round's operations: `E(4)`, `G(g)`, `D(1)`. -/
def roundOps : List Op := List.replicate 4 .rd ++ (.rd :: List.replicate 2 .smp)

theorem follows_roundP (g : ℕ) : Follows (roundP chalE2 g) roundOps := by
  unfold roundP roundOps
  rw [show List.replicate 4 Op.rd ++ (Op.rd :: List.replicate 2 Op.smp) =
    [Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ((Op.rd :: List.replicate (1 + 1) Op.smp) ++
      [])))) by rfl]
  exact Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
    Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
      Follows.bind' (follows_grp g 1) fun _ ↦ rfl

theorem follows_roundsP (g : ℕ) : ∀ j, Follows (roundsP chalE2 g j) ((List.replicate j roundOps).flatten)
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← List.append_nil (List.flatten _)]
    exact Follows.bind' (follows_roundP g) fun _ ↦ Follows.bind' (follows_roundsP g j) fun _ ↦ rfl

/-- The operations of a level's interface. -/
def tailOps (nh ht wd ko kq i : ℕ) : List Op :=
  (@List.append Op (List.replicate nh .rd)
    (@List.append Op ([.smp])
    (@List.append Op ([.cap ht wd])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (ko + 1) .smp))
    (@List.append Op ([.rd])
    (@List.append Op ((.rd :: List.replicate (kq + 1 + 1) .smp))
    (@List.append Op ([.opn i])
    ([])))))))))

theorem follows_tailP {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i gO gQ : ℕ) (vals) :
    Follows (tailP L chalE2 ht wd i gO gQ vals) (tailOps L.nh ht wd L.ko L.kq i) := by
  unfold tailP tailOps
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grp _ _) fun _ ↦
      Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_grp _ _) fun _ ↦
        Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- The tail sumcheck's operations: `n` rounds `E(2)`, `G(g)`. -/
def sumOps (n : ℕ) : List Op := (List.replicate n [.rd, .rd, .rd, .smp]).flatten

theorem follows_sumP (g : ℕ) (Φ M : List E2 → E2) :
    ∀ n τ c, Follows (sumP chalE2 g Φ M n τ c) (sumOps n)
  | 0, _, _ => rfl
  | n + 1, τ, c => by
    rw [sumOps, List.replicate_succ, List.flatten_cons,
      show [Op.rd, Op.rd, Op.rd, Op.smp] ++ (List.replicate n [Op.rd, Op.rd, Op.rd, Op.smp]).flatten =
        [Op.rd] ++ ([Op.rd] ++ ((Op.rd :: List.replicate (0 + 1) Op.smp) ++ sumOps n)) by rfl]
    exact Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
      Follows.bind' (follows_grp g 0) fun _ ↦ follows_sumP g Φ M n _ _

theorem follows_ite {α : Type} {c : Prop} [Decidable c] {p q : VerifierProgram α} {os : List Op}
    (hp : c → Follows p os) (hq : ¬ c → Follows q os) : Follows (if c then p else q) os := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

/-- **A level with a next one** follows its rounds, its interface and the rest. -/
theorem follows_ladP_mid {n ℓ n' ℓ' : ℕ} (M : MidLv E2 WtE n ℓ n' ℓ') (rest : Lad E2 WtE n' ℓ')
    (os : List Op) (hrest : ∀ w σ, Follows (ladP chalE2 rest w σ) os) (w : WtE.Wt (0 + ℓ))
    (σ : E2) : Follows (ladP chalE2 (.mid M rest) w σ) ((List.replicate ℓ roundOps).flatten ++
      (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i ++ os)) :=
  Follows.bind' (follows_roundsP M.g ℓ) fun _ ↦ Follows.bind' (follows_tailP _ _ _ _ _ _ _)
    fun _ ↦ hrest _ _

/-- **A final level** (`finEOf`) follows its rounds, the final polynomial's `2^κ + ℓ` scalars, the
positions, the openings and the tail sumcheck's `κ` rounds. -/
theorem follows_ladP_finE (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt (0 + ℓ))
    (σ : E2) :
    Follows (ladP chalE2 (.fin (finEOfI pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ sumOps κ))))) :=
  Follows.bind' (follows_roundsP (Params17.foldGrindAt i) ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp gq kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ follows_sumP 2 _ _ κ [] _)
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

theorem follows_ladP_fin (w : WtE.Wt (0 + 5)) (σ : E2) :
    Follows (ladP chalE2 (.fin finD) w σ) ((List.replicate 5 roundOps).flatten ++
      (List.replicate 261 .rd ++ ([.smp] ++ ((.rd :: List.replicate 4 .smp) ++ ([.opn 2] ++ sumOps 8))))) :=
  follows_ladP_finE _ 2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- The opening's operations, level by level. -/
def opsD : List Op :=
  (@List.append Op ((List.replicate 5 roundOps).flatten)
    (@List.append Op (tailOps 5 19 32 16 9 0)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (tailOps 4 17 64 12 6 1)
    (@List.append Op ((List.replicate 5 roundOps).flatten)
    (@List.append Op (List.replicate 261 .rd)
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate 4 .smp))
    (@List.append Op ([.opn 2])
    (sumOps 8))))))))))

theorem whirP_follows_opsD (cl : (List E2 → E2) × E2) : Follows (whirP cl) opsD :=
  follows_ladP_mid mid0 _ _ (fun _ _ ↦ follows_ladP_mid mid1 _ _ (fun _ _ ↦
    follows_ladP_fin _ _) _ _) _ _

theorem opsD_eq : opsOf P17.levs P17.openPart = opsD := by decide +kernel

/-- **The deployed opening follows §6.6 of the schedule** (ASM's `PhasesFollow.whir` at `P17`). -/
theorem whirP_follows (cl : (List E2 → E2) × E2) :
    Follows (whirP cl) (opsOf P17.levs P17.openPart) := by
  rw [opsD_eq]
  exact whirP_follows_opsD cl

end Lvm6.Whir

end ScopeLvm6WhirFollow

section ScopeLvm6LenRun
-- New for lvm6 (WP LEN, F-X8b-1): the bytes an accepting compiled run consumes, counted from the
-- operations the program follows (`Follows`) with each operation's width.


/-!
# The body length of an accepting run (LEN)

`Follows p os` fixes the kinds of the transcript operations but not how many positions a query
opens. Here:

* **`QLen t p`**: every query of `p` to commitment `i` opens `t i` positions. A program following an
  operation list without openings has it for every `t` (`qlen_of_follows`); it composes through
  `bind` (`QLen.bind`).
* **`opB cO oc t cs ws os`**: the bytes of `os` when the reads take the widths `ws` in order (8 past
  the end), a cap of `2^ht` rows of `w` words takes `32 · 2^(cO ht w)` bytes and records its shape,
  and an opening of commitment `i` (shape `(ht, w, lv)` in `cs`) takes `t i · (8 · min (oc ht w) w +
  32 · (ht − lv))` bytes (leaf and path, `Scheme.openAll`).
* **`trun_len`**: an accepting `Scheme.trun` of a program that follows `os` and has `QLen t` consumes
  exactly `opB S.capOf S.occ t (shapes of caps) ws os` bytes of its body, when the scheme's read
  widths from the history's read index on are `ws`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS

/-! ## `QLen`: the number of positions each query opens -/

/-- **Every query to commitment `i` opens `t i` positions.** -/
def QLen {α : Type} (t : ℕ → ℕ) : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .grind _ k => QLen t k
  | .read k => ∀ x, QLen t (k x)
  | .sample k => ∀ c, QLen t (k c)
  | .commit _ _ k => QLen t k
  | .query i ps k => ps.length = t i ∧ ∀ r, QLen t (k r)

/-- An operation list without openings. -/
def NoOpn (os : List Op) : Prop := ∀ i, Op.opn i ∉ os

section QLen

variable {α β : Type} {t : ℕ → ℕ}

theorem QLen.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : QLen t p)
    (hf : ∀ a, QLen t (f a)) : QLen t (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | grind _ _ ih => exact ih hp
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | commit _ _ _ ih => exact ih hp
  | query i ps k ih => exact ⟨hp.1, fun r ↦ ih r (hp.2 r)⟩

theorem QLen.bind' {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : QLen t p)
    (hf : ∀ a, QLen t (f a)) : QLen t (p >>= f) :=
  QLen.bind hp hf

theorem NoOpn.tail {o : Op} {os : List Op} (h : NoOpn (o :: os)) : NoOpn os :=
  fun i hi ↦ h i (List.mem_cons_of_mem _ hi)

theorem NoOpn.tail' {os : List Op} (h : NoOpn os) : NoOpn os.tail := by
  cases os with
  | nil => exact h
  | cons o os => exact h.tail

/-- **A program following an operation list without openings asks no query.** -/
theorem qlen_of_follows : ∀ {p : VerifierProgram α} {os : List Op}, Follows p os → NoOpn os →
    QLen t p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => h.elim
  | .read _, _, h, ho => fun x ↦ qlen_of_follows (h.2 x) ho.tail'
  | .sample _, _, h, ho => fun c ↦ qlen_of_follows (h.2 c) ho.tail'
  | .commit _ _ k, _, h, ho => qlen_of_follows (p := k) h.2 ho.tail'
  | .query i _ _, os, h, ho => by
    obtain ⟨h1, -⟩ := h
    exfalso
    cases os with
    | nil => simp at h1
    | cons o os =>
      have h2 : o = .opn i := by simpa using h1
      exact ho i (h2 ▸ List.mem_cons_self)

theorem qlen_ite {c : Prop} [Decidable c] {p q : VerifierProgram α} (hp : c → QLen t p)
    (hq : ¬ c → QLen t q) : QLen t (if c then p else q) := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

end QLen

/-- An operation list without openings, as a Boolean. -/
def noOpnB (os : List Op) : Bool := os.all fun o ↦ match o with | .opn _ => false | _ => true

theorem noOpn_of (os : List Op) (h : noOpnB os = true) : NoOpn os := by
  intro i hi
  have := List.all_eq_true.1 h _ hi
  simp at this

/-! ## Counting bytes -/

/-- **The bytes of an operation list** (see the module docstring); `cs` holds the shapes
`(ht, w, lv)` of the commitments so far, `ws` the widths of the reads to come. -/
def opB (cO oc : ℕ → ℕ → ℕ) (t : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → List Op → ℕ
  | _, _, [] => 0
  | cs, ws, .rd :: os => ws.getD 0 8 + opB cO oc t cs ws.tail os
  | cs, ws, .smp :: os => opB cO oc t cs ws os
  | cs, ws, .cap ht w :: os => 32 * 2 ^ cO ht w + opB cO oc t (cs ++ [(ht, w, cO ht w)]) ws os
  | cs, ws, .opn i :: os =>
    (match cs[i]? with
      | some (ht, w, lv) => t i * (8 * min (oc ht w) w + 32 * (ht - lv))
      | none => 0) + opB cO oc t cs ws os

/-- The shape of a commitment record. -/
def shp (ci : CapI) : ℕ × ℕ × ℕ := (ci.ht, ci.wd, ci.lv)

namespace Len

variable (S : Scheme) (L : Log)

theorem climb_len : ∀ (n : ℕ) (d : Digest) (q : ℕ) (body : Bytes) (top : Digest) (rest : Bytes),
    (Scheme.climb n d q body).runLog L = some (some (top, rest)) → body.length = 32 * n + rest.length
  | 0, d, q, body, top, rest, h => by
    simp only [Scheme.climb, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | n + 1, d, q, body, top, rest, h => by
    unfold Scheme.climb at h
    split at h
    · simp [OProg.runLog] at h
    · rename_i hb
      simp only [OProg.runLog] at h
      obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.1 h
      have := climb_len n e.2 (q / 2) (body.drop 32) top rest h
      rw [List.length_drop] at this
      omega

theorem openOne_len (ci : CapI) (p : ℕ) (body : Bytes) (r : List K) (rest : Bytes)
    (h : (S.openOne ci p body).runLog L = some (some (r, rest))) :
    body.length = S.lb ci + 32 * (ci.ht - ci.lv) + rest.length := by
  unfold Scheme.openOne at h
  split at h
  · simp [OProg.runLog] at h
  · rename_i hb
    simp only [OProg.runLog] at h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.1 h
    try simp only at h
    rw [OProgFacts.runLog_bind] at h
    obtain ⟨o, hc, h⟩ := Option.bind_eq_some_iff.1 h
    rcases o with _ | ⟨top, rest'⟩
    · simp [OProg.runLog] at h
    · simp only [OProg.runLog] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := climb_len L _ _ _ _ _ _ hc
        rw [List.length_drop] at this
        omega
      · simp at h

theorem openAll_len (ci : CapI) : ∀ (ps : List ℕ) (body : Bytes) (rows : List (List K)) (rest : Bytes),
    (S.openAll ci ps body).runLog L = some (some (rows, rest)) →
    body.length = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) + rest.length
  | [], body, rows, rest, h => by
    simp only [Scheme.openAll, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | p :: ps, body, rows, rest, h => by
    simp only [Scheme.openAll] at h
    rw [OProgFacts.runLog_bind] at h
    obtain ⟨o, h1, h⟩ := Option.bind_eq_some_iff.1 h
    rcases o with _ | ⟨r, rest₁⟩
    · simp [OProg.runLog] at h
    · try simp only at h
      rw [OProgFacts.runLog_bind] at h
      obtain ⟨o', h2, h⟩ := Option.bind_eq_some_iff.1 h
      rcases o' with _ | ⟨rs, rest₂⟩
      · simp [OProg.runLog] at h
      · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have e1 := openOne_len S L ci p body r rest₁ h1
        have e2 := openAll_len ci ps rest₁ rs rest₂ h2
        rw [List.length_cons, e1, e2]
        ring

theorem getD_tail (ws : List ℕ) (k : ℕ) : ws.tail.getD k 8 = ws.getD (k + 1) 8 := by
  cases ws <;> simp

/-- **An accepting run consumes `opB` bytes**: if `trun` accepts a program that follows `os`, whose
queries open `t i` positions, and the reads from the history's index on take the widths `ws`, the
body has `opB S.capOf S.occ t (shapes of caps) ws os` bytes. -/
theorem trun_len (t : ℕ → ℕ) : ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ)
    (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    S.trun L p st buf caps body h = some (true, h') →
    body.length = opB S.capOf S.occ t (caps.map shp) ws os := by
  intro p
  induction p with
  | ret b =>
    intro os ws st buf caps body h h' hF _ _ hr
    have hos : os = [] := hF
    subst hos
    simp only [Scheme.trun, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hr
    have := hr.1.2
    simp only [List.isEmpty_iff] at this
    simp [this, opB]
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ hr; simp [Scheme.trun] at hr
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws st buf caps body h h' hF hQ hw hr
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      simp only [Scheme.trun] at hr
      split at hr
      · simp at hr
      · rename_i hb
        have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (List.take (S.rw (nReads h)) body))]) + j) =
            ws.tail.getD j 8 := by
          intro j
          rw [getD_tail, ← hw (j + 1), nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
        have := ih _ os ws.tail st _ caps _ _ h' (h2 _) (hQ _) hw' hr
        rw [List.length_drop] at this
        have h0 := hw 0
        simp only [Nat.add_zero] at h0
        simp only [opB]
        omega
  | sample k ih =>
    intro os ws st buf caps body h h' hF hQ hw hr
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .smp := by simpa using h1
      subst ho
      simp only [Scheme.trun] at hr
      split at hr
      · obtain ⟨e, -, hr⟩ := Option.bind_eq_some_iff.1 hr
        have hw' : ∀ j, S.rw (nReads (h ++ [Ev.sample (S.chal e.2)]) + j) = ws.getD j 8 := by
          intro j; rw [nReads_sample]; exact hw j
        exact ih _ os ws _ _ caps body _ h' (h2 _) (hQ _) hw' hr
      · simp at hr
  | commit ht w k ih =>
    intro os ws st buf caps body h h' hF hQ hw hr
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      simp only [Scheme.trun] at hr
      split at hr
      · simp at hr
      · rename_i hb
        have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w (S.wordOf L (S.capI ht w body))]) + j) =
            ws.getD j 8 := by
          intro j; rw [nReads_commit]; exact hw j
        have := ih os ws st _ _ _ _ h' h2 hQ hw' hr
        rw [List.length_drop, List.map_append] at this
        simp only [opB]
        have hc : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
        have hs : shp (S.capI ht w body) = (ht, w, S.capOf ht w) := rfl
        rw [List.map_singleton, hs] at this
        rw [← hc]
        omega
  | query i ps k ih =>
    intro os ws st buf caps body h h' hF hQ hw hr
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .opn i := by simpa using h1
      subst ho
      obtain ⟨hq1, hq2⟩ := hQ
      simp only [Scheme.trun] at hr
      split at hr
      next => simp at hr
      next ci hci =>
        obtain ⟨o, ho, hr⟩ := Option.bind_eq_some_iff.1 hr
        rcases o with _ | ⟨rows, rest⟩
        · simp at hr
        · have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
            intro j; rw [nReads_query]; exact hw j
          have e1 := ih rows os ws st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hr
          have e2 := openAll_len S L ci ps body rows rest ho
          have hm : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by
            rw [List.getElem?_map, hci]; rfl
          simp only [opB, hm]
          rw [e2, e1, hq1]
          simp only [Scheme.lb]

end Len

end Lvm6

end ScopeLvm6LenRun

section ScopeLvm6MultiaffPhases
-- New for lvm6 (WP MA): the claims every phase of `prog6` returns are multiaffine (W1 F-3):
-- claim 0 (`commit6`), the tree batch (`K.treeProgS6`), the typed phase (`Ty.typedPhase6`).




/-!
# Every claim a phase returns is multiaffine

Each statement is the unfolded body of WP ASM's `Stmt.commitMA`, `Stmt.treeMA`, `Stmt.typedMA`
(`Lvm6AsmSpec` on `lvm6/ASM-ma`; `PhaseSpecs.maCommit/maTree/maTyped`), so `commit6_ma`,
`treeProgS6_ma`, `typedPhase6_ma_at inst` close them as they are:

* **`commit6_ma`**: claim 0 of §6.1 is `(eq(z₀, ·), y₀)`.
* **`treeProgS6_ma`**: the tree batch's claims are `(eq(c.1, ·), c.2)` for its 13 columns
  (`K.toS`), whatever the program read.
* **`typedPhase6_ma`**: the typed phase's seven claims: the `C_rec` claims (relayout point, `σ′`)
  under `recClaim`'s slot selector, the `C_main` claims (register sums of `eqAtF`, the mini-bus's
  three sums of `eq_above · eq` block weights).
* The sponge phase (`Stmt.spongeMA`) waits for WP SPH's `spongePhase6`: its claims are
  `eqClaims_multiaffine` when they are `(eq(a, ·), v)` as the tree's.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Claim 0 and the tree batch -/

theorem commit6_ma (sh : Shape) :
    RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (commit6 sh) := by
  unfold commit6
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  exact eqClaim_multiaffine sh.M z y

theorem treeProgS6_ma (sh : Shape) (x : Hdr) :
    RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (K.treeProgS6 sh x) := by
  unfold K.treeProgS6
  split_ifs
  · refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
    exact eqClaims_multiaffine sh.M (K.treeColsS (sh.logN + 1) x.h out)
  all_goals trivial

/-! ## The typed phase -/

section Typed

open Lvm6.Mb Lvm6.Ty

theorem isMA_regClaimE (Ti : TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ) (r : List E2) (v : E2) (ν : ℕ) :
    IsMA ν (regClaimE Ti s w r v).1 := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i))).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regClaimE, regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i)))
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_eqAtF ν _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

/-- The typed claims at `E2`, on both windows, at every length. -/
def TypedMA (out : OpenClaimsE) : Prop :=
  (∀ c ∈ out.1, ∀ ν, IsMA ν c.1) ∧ ∀ c ∈ out.2, ∀ ν, IsMA ν c.1

theorem typedProgE_ma (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    RetAll TypedMA (typedProgE Ti L pw acc) := by
  unfold typedProgE
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  show TypedMA (typedClaimsE Ti w.1 w.2.2)
  refine ⟨fun c hc ν ↦ ?_, fun c hc ν ↦ ?_⟩
  · simp only [typedClaimsE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact isMA_regClaimE _ _ _ _ _ ν
    · exact isMA_regClaimE _ _ _ _ _ ν
  · simp only [typedClaimsE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact isMA_regClaimE _ _ _ _ _ ν
    · exact isMA_regClaimE _ _ _ _ _ ν

/-- **The typed phase's claims are multiaffine** (`recClaim` places the `C_rec` ones). -/
theorem typedPhase6_ma (sh : Shape) (i : TyInst6) :
    RetAll (fun out : List StackClaim6 ↦ ∀ c ∈ out, c.Multiaffine sh.M) (typedPhase6 sh i) := by
  unfold typedPhase6
  split
  · refine RetAll.bind (RetAll.mono (fun out hout ↦ ?_) (typedProgE_ma i.Ti L6 i.pw i.acc))
    show ∀ c ∈ claimsOnStack out, c.Multiaffine sh.M
    intro c hc
    simp only [claimsOnStack, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | hc
    · exact (isMA_above ⟨16, recOff⟩ (hout.1 c' hc') sh.M).multiaffine
    · exact (hout.2 c hc sh.M).multiaffine
  · trivial

/-- `typedPhase6_ma` at an instance map `inst` (the form of WP ASM's `Stmt.typedMA`). -/
theorem typedPhase6_ma_at (inst : Hdr → TyInst6) :
    ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M)
      (typedPhase6 sh (inst x)) :=
  fun sh x ↦ typedPhase6_ma sh (inst x)

end Typed

end Lvm6

end ScopeLvm6MultiaffPhases

section ScopeLvm6WhirCommit
-- New for lvm6 (WP W1). T3a `commitSpec6` for ASM's §6.1 program `commit6` with W1's seam `I6`:
-- from the empty history, the commitment, the bind, the OOD group `G(18), D(23)` and `y₀` reach a
-- pinned history (the OOD answer present, at most one candidate) with one commitment on which the
-- returned claim 0 ties the candidates to the level-0 ball. The OOD group's escape is the pin's
-- collision: two distinct ball members (at most 80) with equal multilinear extensions at `z₀`,
-- `C(80, 2)·24` points per `|E2|^23` (Schwartz–Zippel, `card_mle_eq_le`), admitted by PARAM at
-- grind 18. The claim is tied to the history by the run's trace (`Spec.traceAnd`).




/-!
# `commitSpec6` (W1)

* `Spec.traceAnd`: a postcondition fact about the whole run, from the precondition and the run.
* `after_bind_ret` and the run lemmas of `readCommitment`, `e2Sep`, `grp6`, `e2Read`; `commit6_run`.
* `evalS w q`, `GoodW w cs`: no two distinct ball members have the same value under the weight `w`;
  `card_collide_le`, `grpE_good_le`.
* **`commitSpec6_W1 : Stmt.commitSpec6 I6 commit6`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## A trace fact in the postcondition -/

open Classical in
/-- **A run fact joins the postcondition**: if every run from a history in `Pre` returning `a`
satisfies `R a`, the specification also gives `R`. -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.traceAnd {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p Pre Post εmax L T)
    (R : α → List Ev → Prop)
    (hR : ∀ h₀ l a, Pre h₀ → p.Reach h₀ l → p.after l = some (.ret a) → R a (h₀ ++ l)) :
    Spec p Pre (fun a h ↦ Post a h ∧ R a h) εmax L T where
  D h₀ l := S.D h₀ l ∧ Pre h₀
  V h₀ l := if Pre h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D h₀ hp := ⟨S.start_D h₀ hp, hp⟩
  start_V h₀ hp := by rw [if_pos hp]; exact S.start_V h₀ hp
  read x hr ha hD := ⟨S.read x hr ha hD.1, hD.2⟩
  grind hr ha hD := ⟨S.grind hr ha hD.1, hD.2⟩
  commit word hr ha hws hD := ⟨S.commit word hr ha hws hD.1, hD.2⟩
  sample {h₀ l k} hr ha := by
    by_cases hp : Pre h₀
    · simp only [if_pos hp]; exact S.sample hr ha
    · simp only [if_neg hp]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ l i ps k rows} hr ha hans := by
    by_cases hp : Pre h₀
    · simp only [if_pos hp]; exact S.query hr ha hans
    · simp only [if_neg hp]; exact le_rfl
  moveEnd {h₀ l q} hr ha hm hnD := by
    by_cases hp : Pre h₀
    · rw [if_pos hp]; exact S.moveEnd hr ha hm fun h ↦ hnD ⟨h, hp⟩
    · rw [if_neg hp]
  retEnd {h₀ l a} hr ha hnD := by
    by_cases hp : Pre h₀
    · rw [if_pos hp]; exact S.retEnd hr ha fun h ↦ hnD ⟨h, hp⟩
    · rw [if_neg hp]
  retDoom hr ha hD := by rw [if_pos hD.2]; exact S.retDoom hr ha hD.1
  post hr ha hD := ⟨S.post hr ha hD.1, hR _ _ _ hD.2 hr ha⟩
  bound hr hne hem hD := by rw [if_pos hD.2]; exact S.bound hr hne hem hD.1

/-! ## Runs of the §6.1 pieces -/

section Runs

variable {α β : Type}

theorem after_ret_eq {a : α} {l : List Ev} {q : VerifierProgram α}
    (h : (VerifierProgram.ret a).after l = some q) : l = [] ∧ q = .ret a := by
  cases l with
  | nil => simp [VerifierProgram.after] at h; exact ⟨rfl, h.symm⟩
  | cons e es => cases e <;> simp [VerifierProgram.after] at h

theorem bind_ret_eq {p : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : p.bind f = .ret b) : ∃ a, p = .ret a ∧ f a = .ret b := by
  cases p <;> simp_all [VerifierProgram.bind]

/-- **A return of a bind** splits into a return of each part. -/
theorem after_bind_ret {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p.bind f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) := by
  rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, hr⟩ | ⟨a, l₁, l₂, hl, h1, _, h2⟩
  · obtain ⟨a, rfl, hfa⟩ := bind_ret_eq hr.symm
    exact ⟨a, l, [], by simp, hq, by simp [VerifierProgram.after, hfa]⟩
  · exact ⟨a, l₁, l₂, hl, h1, h2⟩

theorem readCommitment_run {ht w : ℕ} {l : List Ev} {a : Unit}
    (h : (VerifierProgram.readCommitment ht w).after l = some (.ret a)) :
    ∃ W, l = [Ev.commit ht w W] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
    rename_i ht' w' W
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨W, rfl⟩

theorem e2Sep_run {l : List Ev} {a : Unit} (h : e2Sep.after l = some (.ret a)) :
    ∃ b, l = [Ev.sample b] := by
  rcases l with _ | ⟨e, es⟩
  · simp [e2Sep, VerifierProgram.after, VerifierProgram.sampleChallenge, VerifierProgram.bind] at h
  · cases e <;> simp [e2Sep, VerifierProgram.after, VerifierProgram.sampleChallenge,
      VerifierProgram.bind] at h
    rename_i b
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨b, rfl⟩

theorem e2Read_run {l : List Ev} {y : E2} (h : e2Read.after l = some (.ret y)) :
    ∃ x, l = [Ev.read x] ∧ y = e2OfE x := by
  rcases l with _ | ⟨e, es⟩
  · simp [e2Read, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [e2Read, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    exact ⟨x, rfl, (by simpa using h2.symm : e2OfE x = y).symm⟩

theorem drawN_run {γ : Type} {f : List E → VerifierProgram γ} {c : γ} :
    ∀ (n : ℕ) (l : List Ev), (drawN n f).after l = some (.ret c) →
      ∃ cs l', cs.length = n ∧ l = cs.map Ev.sample ++ l' ∧ (f cs).after l' = some (.ret c)
  | 0, l, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, l, h => by
    rcases l with _ | ⟨e, es⟩
    · simp [drawN, VerifierProgram.after] at h
    · cases e <;> simp [drawN, VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run (f := fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs, l', by simp [hlen], rfl, hf⟩

/-- **A run of a group** to its values: the nonce, the ground draw, `k` draws. -/
theorem grp6_run {g k : ℕ} {l : List Ev} {ys : List E2} (h : (grp6 g k).after l = some (.ret ys)) :
    ∃ (x c : E) (cs : List E), l = Ev.read x :: Ev.sample c :: cs.map Ev.sample ∧ cs.length = k ∧
      ys = e2OfE c :: cs.map e2OfE := by
  rcases l with _ | ⟨e, es⟩
  · simp [grp6, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [grp6, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e, es⟩
    · simp [draws6, VerifierProgram.after] at h
    · cases e <;> simp [draws6, VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run k es h
        obtain ⟨rfl, hr⟩ := after_ret_eq hf
        exact ⟨x, c, cs, by simp, hlen,
          (by simpa using hr.symm : e2OfE c :: cs.map e2OfE = ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h

end Runs

/-! ## The run of §6.1 -/

theorem commit6_run {ht wd : ℕ} {l : List Ev} {c₀ : StackClaim6}
    (h : (VerifierProgram.readCommitment ht wd >>= fun _ ↦ e2Sep >>= fun _ ↦ grp6 17 21 >>= fun z ↦
      e2Read >>= fun y ↦ (pure (fun pt ↦ eqPt z pt, y) : VerifierProgram StackClaim6)).after l =
      some (.ret c₀)) :
    ∃ (W : Word) (b x c : E) (cs : List E) (y : E),
      l = [Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]) ∧ cs.length = 21 ∧
      c₀ = (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) := by
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨b, rfl⟩ := e2Sep_run h2
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc⟩ := after_ret_eq hD
  refine ⟨W, b, x, c, cs, y', by simp, hlen, ?_⟩
  exact (by simpa using hc.symm :
    ((fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y') : StackClaim6) = c₀).symm

theorem claim0_run {ht wd : ℕ} (W : Word) (b x c y : E) (cs : List E) (hcs : cs.length = 21) :
    claim0 ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) =
      (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) ∧
    HasOod ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) := by
  have hf : firstCommit ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) = 0 := rfl
  refine ⟨?_, ⟨by simp [commits], by rw [hf]; simp [hcs]⟩⟩
  unfold claim0 oodZ oodY
  rw [hf]
  have hz : ((([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])).drop 3).take 22).map evVal = e2OfE c :: cs.map e2OfE := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append]
    rw [List.take_succ_cons, List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs])]
    simp [evVal, Function.comp_def]
  have hy : (([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))[0 + 25]?.map evVal).getD 0 = e2OfE y := by
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  rw [hz, hy]

/-! ## The pin's collision count -/

/-- The level-0 ball of a list of commitments. -/
noncomputable def ballC (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decD '' ↑(tupleList (domE 21 (by norm_num)) (wordE true 0 (0 + 5) 21 cs) (532601 - 5)
    (2 ^ 17 - 1 + 5))

theorem ballD_ballC (h : List Ev) : ballD h = ballC (commits h) := ballD_eq h

/-- A weight's value on a stack (the left side of `Holds 22`). -/
noncomputable def evalS (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 22), w (boolPt 22 x) * algebraMap K E2 (q x)

/-- No two distinct ball members have the same value under `w`. -/
def GoodW (w : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballC cs, ∀ q' ∈ ballC cs, q ≠ q' → evalS w q ≠ evalS w q'

/-- A stack's cube table. -/
noncomputable def tabQ (q : Stack) : (Fin 22 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem eqPt_ofFn {n : ℕ} (u v : Fin n → E2) :
    eqPt (List.ofFn u) (List.ofFn v) = ∏ i, (u i * v i + (1 + u i) * (1 + v i)) := by
  have : List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (List.ofFn u) (List.ofFn v) =
      List.ofFn fun i ↦ u i * v i + (1 + u i) * (1 + v i) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  rw [eqPt, this, List.prod_ofFn]

theorem boolPt_bits (b : Fin 22 → Bool) :
    boolPt 22 (bitsToNat b) = List.ofFn fun i : Fin 22 ↦ if b i then (1 : E2) else 0 := by
  rw [boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalS_eq_mle (u : Fin 22 → E2) (q : Stack) :
    evalS (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQ q) := by
  unfold evalS
  rw [← (bitsEquiv 22).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bits, eqPt_ofFn, mul_comm]
  unfold tabQ
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decD_periodic (U : Tup E2 (0 + 5)) (x : ℕ) :
    decD U x = decD U (bitsToNat fun i : Fin 22 ↦ x.testBit i) := by
  have e1 : (fun i : Fin (0 + 5) ↦ (bitsToNat fun i : Fin 22 ↦ x.testBit i).testBit (17 + i)) =
      fun i : Fin (0 + 5) ↦ x.testBit (17 + i) := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 22 ↦ x.testBit i) (Fin.natAdd 17 i)
  have e2 : (fun i : Fin 17 ↦ (bitsToNat fun i : Fin 22 ↦ x.testBit i).testBit i) =
      fun i : Fin 17 ↦ x.testBit i := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 22 ↦ x.testBit i) (Fin.castAdd 5 i)
  show _ = (lowMsgF 17 (U fun i ↦ (bitsToNat fun i : Fin 22 ↦ x.testBit i).testBit (17 + i))
    fun i ↦ (bitsToNat fun i : Fin 22 ↦ x.testBit i).testBit i).re
  rw [e1, e2]
  rfl

theorem tabQ_ne {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ ballC cs) (hq' : q' ∈ ballC cs)
    (hne : q ≠ q') : tabQ q ≠ tabQ q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decD_periodic U x, decD_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

theorem ballC_finite (cs : List (ℕ × ℕ × Word)) : (ballC cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballC_card (cs : List (ℕ × ℕ × Word)) : (ballC_finite cs).toFinset.card ≤ 95 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballC_finite cs)]
  have := ballD_card ([Ev.commit 0 0 fun _ ↦ []] ++ [])
  unfold ballC
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

open Classical in
/-- **The pin's bad points**: at most `C(95, 2)·22·|E2|^21`. -/
theorem card_collide_le (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 22 → E2 ↦ ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs).card ≤
      Nat.choose 95 2 * 22 * Fintype.card E2 ^ 21 := by
  set B := (ballC_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 22 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval u (tabQ q) = mleEval u (tabQ q')
  have hsub : (univ.filter fun u : Fin 22 → E2 ↦ ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodW, not_forall, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballC_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballC_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_⟩
      rwa [evalS_eq_mle, evalS_eq_mle] at he
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 22 * Fintype.card E2 ^ 21 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballC_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballC_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (card_mle_eq_le (tabQ_ne hq hq' hne))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact he
    · exact he.symm
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 22 * Fintype.card E2 ^ 21 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (22 * Fintype.card E2 ^ 21) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 95 2 * (22 * Fintype.card E2 ^ 21) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballC_card cs))
    _ = _ := by ring

/-- The OOD group's escape at `P17`. -/
noncomputable def eOod0 : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 17 * ((Nat.choose 95 2 * 22 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)

theorem eOod0_le : eOod0 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eOod0
  rw [card_E2]
  apply adm_le
  rw [Nat.choose_two_right]
  decide +kernel

open Classical in
theorem grpE_good_le (cs : List (ℕ × ℕ × Word)) :
    grpE E2 17 21 (fun u ↦ ¬ (cs.length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs)) ≤
      eOod0 ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOod0
    have hq : Fintype.card E2 ≠ 0 := Fintype.card_ne_zero
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 17 * (((Nat.choose 95 2 * 22 : ℕ) : ℝ≥0∞) *
            (Fintype.card E2 : ℝ≥0∞) ^ 21) / (Fintype.card E2 : ℝ≥0∞) ^ (21 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collide_le cs
      _ = _ := by rw [← mul_assoc, ennr_div_pow _ hq]
  · exact Or.inr hl

/-! ## The specification -/

theorem avgN_zero_le : ∀ (n : ℕ), avgN n (fun _ ↦ (0 : ℝ≥0∞)) ≤ 0
  | 0 => le_rfl
  | n + 1 => avgE_le_of_le fun _ ↦ avgN_zero_le n

theorem grpEsc_false {g k : ℕ} {P : Prop} (hP : ¬ P) : grpEsc g k (fun _ ↦ P) ≤ 0 := by
  unfold grpEsc
  refine avgE_le_of_le fun c ↦ ?_
  split_ifs
  · simp only [indE_of_not hP]
    exact avgN_zero_le k
  · exact le_rfl

/-- A group keeps an invariant of the commitments, at any grind (escape `0`). -/
noncomputable def grp6_keep (g k : ℕ) (Inv : List (ℕ × ℕ × Word) → Prop) :
    Spec (grp6 g k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) Lvm6.εI 0 0 :=
  (Spec.exPre (Pre := fun cs₀ h ↦ Doomed (cmap cs₀) (onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
    (doomGrp6 (εmax := Lvm6.εI) (T := 0) (cmap_stable cs₀) (cmap_card cs₀) (onTrue (¬ Inv cs₀))
      (fun _ ↦ onTrue (¬ Inv cs₀)) 0 (fun q hq ↦ by
        cases q with
        | false => exact absurd trivial hq
        | true => exact grpEsc_false (P := ¬ Inv cs₀) hq) εI_lt_one (by simp)).mono (fun _ h ↦ h)
      (fun _ h hp ↦ by
        obtain ⟨hc, hI⟩ := doomed_onTrue.mp hp.2
        rw [hc]
        exact not_not.mp hI) le_rfl le_rfl le_rfl).mono
    (fun h hI ↦ ⟨commits h, doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

theorem ofFn_gv {n : ℕ} {z : List E2} (hz : z.length = n) : List.ofFn (gv (k := n) z) = z :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, gv]
    rw [List.getD_eq_getElem _ _ h2]

/-- The §6.1 program with `P17`'s OOD constants. -/
noncomputable def commitPD (ht wd : ℕ) : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment ht wd >>= fun _ ↦ e2Sep >>= fun _ ↦ grp6 17 21 >>= fun z ↦
    e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

noncomputable def cCommit (ht wd : ℕ) :
    Spec (VerifierProgram.readCommitment ht wd) (fun h ↦ h = [])
      (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  Spec.commitP (Pre := fun h ↦ h = []) (Post := fun _ h ↦ (commits h).length = 1) ht wd
    (fun h₀ W hP _ ↦ by subst hP; rfl) (by positivity)

noncomputable def cSep : Spec e2Sep (fun h ↦ (commits h).length = 1)
    (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  chalE2.sepSpec (fun cs ↦ cs.length = 1) Lvm6.εI 0

noncomputable def cGrp0 : Spec (grp6 17 21) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn (gv (k := 22) z)) pt)
      (commits h)) ∧ z.length = 22) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 17 21 (by show 17 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) eOod0
      (eOod0_le.trans_lt εI_lt_one)
      (fun cs hl ↦ (grpE_good_le cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOod0_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 22)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrp : Spec (grp6 17 21) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  cGrp0.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_gv hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

noncomputable def cRead (z : List E2) : Spec e2Read
    (fun h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h))
    (fun _ h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI)
    (Inv := fun cs ↦ cs.length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) cs) (by positivity)

/-- The core's postcondition: one commitment, and claim 0's weight separates the ball. -/
def CorePost (c₀ : StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z : List E2, ∃ y : E2, c₀ = (fun pt ↦ eqPt z pt, y) ∧
    GoodW (fun pt ↦ eqPt z pt) (commits h)

/-- The core: one commitment, and no two ball members with the same value of claim 0. -/
noncomputable def commitCore (ht wd : ℕ) :
    Spec (commitPD ht wd) (fun h ↦ h = []) CorePost Lvm6.εI 0 0 :=
  (cCommit ht wd).bind' fun _ ↦ cSep.bind' fun _ ↦ cGrp.bind' fun z ↦ (cRead z).bind' fun y ↦
    (Spec.ret (Post := CorePost) (fun pt ↦ eqPt z pt, y)).mono
      (fun _ hp ↦ ⟨hp.1, z, y, rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem holds_iff (c : StackClaim6) (q : Stack) : c.Holds 22 q ↔ evalS c.1 q = c.2 := Iff.rfl

/-- **§6.1 at a keyed shape**: pinned, one commitment, claim 0 tied. -/
noncomputable def commitSpecKey (ht wd : ℕ) :
    Spec (commitPD ht wd) (fun h ↦ h = [])
      (fun c₀ h ↦ ID.pinned h ∧ (commits h).length = 1 ∧ ID.Tied 22 c₀ h) Lvm6.εI 0 0 :=
  ((commitCore ht wd).traceAnd (fun c₀ h ↦ c₀ = claim0 h ∧ HasOod h)
    (fun h₀ l c₀ hp _ ha ↦ by
      subst hp
      obtain ⟨W, b, x, c, cs, y, rfl, hcs, rfl⟩ := commit6_run ha
      obtain ⟨h1, h2⟩ := claim0_run (ht := ht) (wd := wd) W b x c y cs hcs
      simpa using ⟨h1.symm, h2⟩)).mono (fun _ h ↦ h)
    (fun c₀ h hp ↦ by
      obtain ⟨⟨hl, z, y, hc0, hg⟩, hcl, hood⟩ := hp
      have h1 : (claim0 h).1 = fun pt ↦ eqPt z pt := by rw [← hcl, hc0]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballD_ballC h
        have e1 := (holds_iff _ _).mp hq.2
        have e2 := (holds_iff _ _).mp hq'.2
        rw [h1] at e1 e2
        exact hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne (e1.trans e2.symm)
      · rw [hcl]
        exact ⟨fun hh ↦ ⟨hqb, hh⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl

noncomputable def cReadT : Spec e2Read (fun h ↦ (commits h).length = 1)
    (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI) (Inv := fun cs ↦ cs.length = 1) (by positivity)

/-- **§6.1 elsewhere**: one commitment (the seam is empty). -/
noncomputable def commitSpecTriv (sh : Shape) :
    Spec (commit6 sh) (fun h ↦ h = [])
      (fun c₀ h ↦ Itriv.pinned h ∧ (commits h).length = 1 ∧ Itriv.Tied sh.M c₀ h) Lvm6.εI 0 0 :=
  ((cCommit _ _).bind' fun _ ↦ cSep.bind' fun _ ↦
    (grp6_keep _ _ (fun cs ↦ cs.length = 1)).bind' fun z ↦ cReadT.bind' fun y ↦
    Spec.ret (Post := fun c₀ h ↦ (commits h).length = 1) (fun pt ↦ eqPt z pt, y)).mono
    (fun _ h ↦ h) (fun _ _ hl ↦ ⟨trivial, hl, fun q hq ↦ absurd hq (Set.notMem_empty q)⟩) le_rfl
    le_rfl le_rfl

theorem commit6_key {sh : Shape} (hk : openKey sh = true) :
    commit6 sh = commitPD (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd := by
  simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hM : sh.M = 22 := by rw [hk.1.1.1.1.1.1]; rfl
  have hg : (sh.lvl 0).gOod = 17 := by
    simp only [Shape.lvl, hk.1.1.1.1.2]
    rfl
  unfold commit6 commitPD
  rw [hM, hg]

/-- **T3a `commitSpec6`** (W1): ASM's §6.1 program meets `commitSpec6` with W1's seam `I6`. -/
theorem commitSpec6_W1 : Stmt.commitSpec6 I6 commit6 := fun sh ↦ by
  by_cases hk : openKey sh = true
  · rw [show I6 sh = ID from if_pos hk, openKey_M hk, commit6_key hk]
    exact ⟨commitSpecKey _ _⟩
  · rw [show I6 sh = Itriv from if_neg hk]
    exact ⟨commitSpecTriv sh⟩

end Lvm6.Whir

end ScopeLvm6WhirCommit

section ScopeLvm6XBRunS
-- Shape B (slack ladder): the runs of the threshold pieces over `chalE2T` (`grpT_run`, `roundPT_run`,
-- `tailP2_hi`). Used by `Subfield32GlueXBRunS`.




/-!
# The runs of the slack pieces

* `readF_run`, `readFs_run`, `grpT_run`, `roundPT_run`, **`tailP2_hi`**.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open LeanVM.Parameters (E E2 e2OfE)

theorem readF_run {l : List Ev} {y : E2} (h : (readF chalE2).after l = some (.ret y)) :
    ∃ x, l = [Ev.read x] ∧ y = e2OfE x := by
  rcases l with _ | ⟨e, es⟩
  · simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
    rename_i x
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    refine ⟨x, rfl, ?_⟩
    have h3 : VerifierProgram.ret (chalE2.rd x) = VerifierProgram.ret y := h2.symm
    exact (VerifierProgram.ret.inj h3).symm

theorem readFs_run : ∀ (n : ℕ) {l : List Ev} {ys : List E2}, (readFs chalE2 n).after l = some (.ret ys) →
    l.length = n ∧ ∀ k < n, ∃ x, l[k]? = some (Ev.read x) ∧ ys.getD k 0 = e2OfE x
  | 0, l, ys, h => by
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨rfl, fun k hk => absurd hk (by omega)⟩
  | n + 1, l, ys, h => by
    obtain ⟨y, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
    obtain ⟨x, rfl, rfl⟩ := readF_run h1
    obtain ⟨ys', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret h2
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : ys = e2OfE x :: ys' := VerifierProgram.ret.inj h5
    subst h6
    obtain ⟨hl, hv⟩ := readFs_run n h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨x, by simp, rfl⟩
    | succ k =>
      obtain ⟨x', h7, h8⟩ := hv k (by omega)
      exact ⟨x', by simpa using h7, by simpa using h8⟩

theorem grpT_run {T k : ℕ} {l : List Ev} {ys : List E2} (h : (chalE2T.grpT T k).after l = some (.ret ys)) :
    ∃ (x c : E) (cs : List E), l = Ev.read x :: Ev.sample c :: cs.map Ev.sample ∧ cs.length = k ∧
      ys = e2OfE c :: cs.map e2OfE := by
  change (grp6P (powOKT T) k).after l = some (.ret ys) at h
  rcases l with _ | ⟨e, es⟩
  · simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e, es⟩
    · simp [draws6P, VerifierProgram.after] at h
    · cases e <;> simp [draws6P, VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run k es h
        obtain ⟨rfl, hr⟩ := after_ret_eq hf
        exact ⟨x, c, cs, by simp, hlen,
          (by simpa using hr.symm : e2OfE c :: cs.map e2OfE = ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h

theorem roundPT_run {T : ℕ} {l : List Ev} {r : Rnd E2} (h : (roundPT chalE2T T).after l = some (.ret r)) :
    ∃ c c' : E, l[5]? = some (Ev.sample c) ∧ l[6]? = some (Ev.sample c') ∧ r.α = e2OfE c ∧ r.β = e2OfE c' := by
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, rfl, -⟩ := readF_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, rfl, -⟩ := readF_run h2
  obtain ⟨_, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, rfl, -⟩ := readF_run h3
  obtain ⟨_, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨_, rfl, -⟩ := readF_run h4
  obtain ⟨v, l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grpT_run h5
  obtain ⟨rfl, h6⟩ := after_ret_eq hE
  match cs, hlen with
  | [c'], _ =>
    have h7 := (VerifierProgram.ret.inj h6).symm
    subst h7
    exact ⟨c, c', by simp, by simp, rfl, rfl⟩

theorem tailP2_hi {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i TO TQ TLam nBind : ℕ)
    (rowBind : List (List LeanVM.Parameters.K) → List E2) (vals)
    {l : List Ev} {o : TailOut2 E2 L.ko L.t n}
    (h : (tailP2 L chalE2T ht wd i TO TQ TLam nBind rowBind vals).after l = some (.ret o)) :
    ∀ k < L.nh, ∃ x, l[k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  obtain ⟨hi, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨hl, hv⟩ := readFs_run L.nh h1
  have ho : o.hi = hi := by
    obtain ⟨_, _, l₃, rfl, -, hB⟩ := after_bind_ret hA
    obtain ⟨_, _, l₄, rfl, -, hC⟩ := after_bind_ret hB
    obtain ⟨_, _, l₅, rfl, -, hD⟩ := after_bind_ret hC
    obtain ⟨_, _, l₆, rfl, -, hE⟩ := after_bind_ret hD
    obtain ⟨_, _, l₇, rfl, -, hF⟩ := after_bind_ret hE
    obtain ⟨_, _, l₈, rfl, -, hG⟩ := after_bind_ret hF
    obtain ⟨_, _, l₉, rfl, -, hH⟩ := after_bind_ret hG
    obtain ⟨_, _, l₁₀, rfl, -, hI⟩ := after_bind_ret hH
    obtain ⟨_, _, l₁₁, rfl, -, hJ⟩ := after_bind_ret hI
    obtain ⟨_, _, l₁₂, rfl, -, hK⟩ := after_bind_ret hJ
    obtain ⟨-, hL⟩ := after_ret_eq hK
    rw [VerifierProgram.ret.inj hL]
  intro k hk
  obtain ⟨x, h1, h2⟩ := hv k hk
  exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [ho]; exact h2⟩

end Lvm6.X

end ScopeLvm6XBRunS
end BroadPackedBundle0200

section BroadLvm6PhBTyCheck
-- Deferred wiring check algebra over `Q_two = Q0 ⊕ Q1`:
-- `matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) 21 o (rx ++ [tx] ++ (ry ++ [ty]))`
-- `= fac0 tx ty * matMleE Q0 lay0 o (rx ++ ry) + fac1 tx ty * matMleE Q1 lay1 o (rx ++ ry)`.


set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open Lvm6.Ty (mleYE wGE matMleE entsE entsE_fit)
open Lvm6.Q2 (entsTwo copyB fac0 fac1 eq_fac0 eq_fac1 eqAtF_split2)
open Finset

/-- An entry's weight at copy `b` on `r_x ‖ t_x ‖ r_y ‖ t_y`. -/
theorem eqAtF_copyXY (rx ry : List E2) (tx ty : E2) (hrx : rx.length = xVars) (hry : ry.length = yVars)
    {x y : ℕ} (hx : x < 2 ^ xVars) (hy : y < 2 ^ yVars) (b : ℕ) (hb : b < 2) :
    eqAtF (rx ++ [tx] ++ (ry ++ [ty])) (x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b)) =
      eqAtF (rx ++ ry) (x + 2 ^ xVars * y) * (eqAtF [tx] b * eqAtF [ty] b) := by
  have hx' : x < 2 ^ rx.length := by rw [hrx]; exact hx
  have e1 : x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b) =
      x + 2 ^ rx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)) := by
    rw [hrx, hry, xVars2, pow_succ]; simp only [List.length_singleton]; ring
  rw [e1, List.append_assoc, eqAtF_split2 _ _ hx', eqAtF_split2 [tx] _ (by simpa using hb),
    eqAtF_split2 ry _ (by rw [hry]; exact hy), ← hrx, eqAtF_split2 _ _ hx']
  ring

/-- **`Q_two`'s matrix extensions split into `fac0 · M̃^{(0)} + fac1 · M̃^{(1)}`.** -/
theorem matMleES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (o : ℕ) (rx ry : List E2) (tx ty : E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) =
      fac0 tx ty * matMleE Q0 lay0 o (rx ++ ry) + fac1 tx ty * matMleE Q1 lay1 o (rx ++ ry) := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
  unfold matMleES matMleE entsTwo
  rw [List.filter_append, List.map_append, List.sum_append, ← eq_fac0, ← eq_fac1,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit0 e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 0 (by norm_num)
    simp only [mul_zero, add_zero] at h
    rw [h, cE]; ring
  · rw [List.filter_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit1 e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 1 (by norm_num)
    simp only [mul_one] at h
    simp only [Function.comp_apply, copyB, cE]
    rw [h]; ring

/-- **The combined `z̃` at the copy bit.** -/
theorem mleYE_Q2 (zz : ℕ → ℕ → FK) (ry : List E2) (ty : E2) (hry : ry.length = yVars) :
    mleYE (ry ++ [ty]) (Ty.zwE (z2 zz)) =
      eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1)) := by
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  unfold mleYE
  rw [List.length_append, List.length_singleton, hry, pow_succ, mul_two, Finset.sum_range_add,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_)
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 0
    rw [mul_zero, add_zero] at h
    rw [h]
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy']
    ring
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 1
    rw [mul_one, hry] at h
    rw [add_comm (2 ^ yVars) y, h]
    simp only [Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy', zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
    ring

/-- **The deferred wiring check's algebra**: with true matrix values at `(r_x ‖ t_x, r_y ‖ t_y)`, the summand is
`wGE γ vs` times the copies' `z̃` combined by the copy bit. -/
theorem wireCheckQ2 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (γ : E2) (rx ry vs : List E2)
    (tx ty : E2) (hry : ry.length = yVars)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty]))) :
    wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 zz)) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1))) := by
  rw [wireGES, wireMES_vs _ _ (fun e he ↦ (entsTwo_fit Q0 lay0 Q1 lay1 h0 h1 e he).1) γ _ _ vs hV,
    mleYE_Q2 zz ry ty hry]

/-- **`γ`-batched four-matrix evaluation of `Φ_Q` directly at `rxy = r_x ‖ r_y`**: eliminates `vs` (`E(4)`) and `κ`. -/
def phiG4E (Q : Program) (lay : Lay) (γ : E2) (rxy : List E2) : E2 :=
  Ty.PhiQE Q lay ([0, 0] ++ rxy) + γ * Ty.PhiQE Q lay ([1, 0] ++ rxy) +
    (γ * γ) * (Ty.PhiQE Q lay ([0, 1] ++ rxy) + Ty.PhiQE Q lay ([1, 1] ++ rxy))

private theorem phiQE_sel (Q : Program) (lay : Lay) (rxy : List E2) (a0 a1 : E2) (w0 : ℕ) (hw0 : w0 < 4)
    (hw : ∀ w < 4, eqAtF [a0, a1] w = if w = w0 then 1 else 0) :
    Ty.PhiQE Q lay ([a0, a1] ++ rxy) = matMleE Q lay w0 rxy := by
  have hphi : Ty.PhiQE Q lay ([a0, a1] ++ rxy) =
      ∑ w ∈ range (2 ^ Ty.selBitsE), eqAtF [a0, a1] w * matMleE Q lay w rxy := by
    simp only [matMleE]
    rw [Ty.sum_sel_filterE (eqAtF [a0, a1]) _ _ (Ty.entsE_o Q lay), Ty.phiQE_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have ho := Ty.entsE_o Q lay e he
    rw [eqAtF_append, eqAtF_mod [a0, a1], List.length_cons, List.length_singleton, Lvm6.Ty.EntT.idxE,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) % 2 ^ (1 + 1) = e.o by omega,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) / 2 ^ (1 + 1) = e.x + 2 ^ xVars * e.y by omega]
    ring
  rw [hphi, show 2 ^ Ty.selBitsE = 4 from rfl, Finset.sum_eq_single w0]
  · rw [hw w0 hw0, if_pos rfl, one_mul]
  · intro w hwr hne
    rw [hw w (Finset.mem_range.mp hwr), if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hw0) h

theorem sum_matMleE_eq_phiG4E (Q : Program) (lay : Lay) (γ : E2) (rxy : List E2) :
    ∑ w ∈ range (2 ^ Ty.selBitsE), γ ^ Ty.kE w * matMleE Q lay w rxy = phiG4E Q lay γ rxy := by
  have h2e : (1 : E2) + 1 = 0 := by decide
  have h0 : Ty.PhiQE Q lay ([0, 0] ++ rxy) = matMleE Q lay 0 rxy :=
    phiQE_sel Q lay rxy 0 0 0 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil]
  have h1 : Ty.PhiQE Q lay ([1, 0] ++ rxy) = matMleE Q lay 1 rxy :=
    phiQE_sel Q lay rxy 1 0 1 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  have h2 : Ty.PhiQE Q lay ([0, 1] ++ rxy) = matMleE Q lay 2 rxy :=
    phiQE_sel Q lay rxy 0 1 2 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  have h3 : Ty.PhiQE Q lay ([1, 1] ++ rxy) = matMleE Q lay 3 rxy :=
    phiQE_sel Q lay rxy 1 1 3 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  unfold phiG4E
  rw [h0, h1, h2, h3, show 2 ^ Ty.selBitsE = 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ty.kE]
  norm_num
  ring

/-- **Direct two-circuit `Φ_two` identity for the batched four matrices** (zero prover-supplied `vs` or `κ`). -/
theorem wireMES_Two_eq_phiG4E (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (γ : E2) (rx ry : List E2) (tx ty : E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    wireMES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 γ (rx ++ [tx]) (ry ++ [ty]) =
      fac0 tx ty * phiG4E Q0 lay0 γ (rx ++ ry) + fac1 tx ty * phiG4E Q1 lay1 γ (rx ++ ry) := by
  have hvs := wireMES_vs (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2
    (fun e he ↦ (entsTwo_fit Q0 lay0 Q1 lay1 h0 h1 e he).1) γ (rx ++ [tx]) (ry ++ [ty])
    ((List.range 4).map fun o ↦ matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])))
    (fun o ho ↦ by simp [List.getD_eq_getElem?_getD, ho])
  rw [hvs, Ty.wGE_eq]
  rw [← sum_matMleE_eq_phiG4E Q0 lay0 γ (rx ++ ry), ← sum_matMleE_eq_phiG4E Q1 lay1 γ (rx ++ ry),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 4 := by simpa [Ty.selBitsE] using Finset.mem_range.mp hw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw',
    Option.map_some, Option.getD_some, matMleES_Two Q0 lay0 Q1 lay1 h0 h1 w rx ry tx ty hrx hry]
  ring

/-- **Direct two-circuit deferred wiring check's algebra** (no `vs` or `κ`). -/
theorem wireCheckTwo_phiG4E (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (γ : E2) (rx ry : List E2)
    (tx ty : E2) (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 zz)) γ (rx ++ [tx]) (ry ++ [ty]) =
      (fac0 tx ty * phiG4E Q0 lay0 γ (rx ++ ry) + fac1 tx ty * phiG4E Q1 lay1 γ (rx ++ ry)) *
        (eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1))) := by
  rw [wireGES, wireMES_Two_eq_phiG4E Q0 lay0 Q1 lay1 h0 h1 γ rx ry tx ty hrx hry, mleYE_Q2 zz ry ty hry]

end Lvm6.PhB
end BroadLvm6PhBTyCheck
