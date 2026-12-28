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

end Lvm6.KB

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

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

/-! ## The frozen HAR statements -/

/-- **CB-1, the tree batch** (statement): the generator `G κ a gate` (lanes from `a`, gated by
`gate`) re-executes `treeProg κ` on the stream laid out by `treeItems κ`. -/
def TreeHarStmt (G : ℕ → ℕ → Cell → BM TreeOutC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell),
    Har gate (G κ a gate) (treeProg κ) (layItems (treeItems κ) a) TreeRep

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

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the wiring sumcheck over `Q_two` for a candidate. -/
def WireEndQ2 (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx ry

end Phase

end Lvm6.PhB

end ScopeLvm6PhBTyWire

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

end Lvm6

end ScopeLvm6AsmProg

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

/-- A fold round's operations: `E(4)`, `G(g)`, `D(1)`. -/
def roundOps : List Op := List.replicate 4 .rd ++ (.rd :: List.replicate 2 .smp)

end Lvm6.Whir

end ScopeLvm6WhirFollow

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

end Runs

/-! ## The pin's collision count -/

theorem eqPt_ofFn {n : ℕ} (u v : Fin n → E2) :
    eqPt (List.ofFn u) (List.ofFn v) = ∏ i, (u i * v i + (1 + u i) * (1 + v i)) := by
  have : List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (List.ofFn u) (List.ofFn v) =
      List.ofFn fun i ↦ u i * v i + (1 + u i) * (1 + v i) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  rw [eqPt, this, List.prod_ofFn]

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

end Lvm6.PhB
end BroadLvm6PhBTyCheck
