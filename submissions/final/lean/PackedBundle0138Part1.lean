import PackedBundle0128

section ScopeLvmE2QPow
-- New for lvm2 E2F (slice S1, E2F-QH2): the proof-of-work rows of the front's ground answers: one auxiliary block
-- (`powRangeRows`, `LvmE2QGad`) per answer, its operand lane 2 of the answer (a stream `K` cell); the lemma from the
-- rows to V's `powOKR g c` on the answer `V` reads there (E2F-LEAD's review action 2).


-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmE2QInstOff`, outside its import closure.)

/-!
# The PoW blocks (`powBlk`, `powBlks`)

An `E2` ground challenge (V's `sampleG g`) is lanes 0–1 of the `E` answer `c = feAt Σ (8 q)` at answer lane `q`;
V requires `powOKR g c`. The circuit adds, per answer, the auxiliary block `powBlk g bw q`: `powRangeRows g` on the
free bit words `bw … bw + 63 − g` and the operand `v = ` the stream cell `q + 2` (lane 2).

* **`powBlks bw as`**: the blocks of the answers `as = [(q, g)]`, bit words consecutive from `bw`
  (`powWords as` of them).
* **`powBlk_ok`**: if the block's rows hold and the stream cell `q + 2` is lane 2 of `c`, then `powOKR g c`.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Typed

/-- **The PoW block of one answer** at lane `q` (`g` bits), its bits the free words `bw + i`. -/
def powBlk (g bw q : Nat) : ABlk :=
  ⟨0, powRangeRows g (fun i => .word (bw + i) 0) (.cell ⟨.K, q + 2, []⟩)⟩

/-- The bit words of the answers. -/
def powWords (as : List (Nat × Nat)) : Nat := (as.map fun a => 64 - a.2).sum

/-- **The PoW block gives V's check**: if its rows hold (at iteration 0) and the `K` cell `q + 2` of the memory read
off the words is lane 2 of the answer `c`, then `powOKR g c`. -/
theorem powBlk_ok (lay : Lay) (z : ℕ → FK) {g bw q : ℕ} (hg : g ≤ 64) {c : FE}
    (hc : (memOf lay z).k (q + 2) = c.c₂) (h : ∀ r ∈ (powBlk g bw q).rows, ARowHolds lay z 0 r) :
    DM.powOKR g c = true := by
  have hv : FE.ofK (aopVal lay z 0 (.cell ⟨.K, q + 2, []⟩)).c₀ = aopVal lay z 0 (.cell ⟨.K, q + 2, []⟩) := rfl
  have := powRange_sem lay z 0 g hg (fun i => .word (bw + i) 0) (.cell ⟨.K, q + 2, []⟩)
    (fun i => ⟨bw + i, 0, rfl⟩) hv h
  apply powOK_of_range hg
  rw [← hc]
  exact this

end Lvm.Q2

end ScopeLvmE2QPow

section ScopeLvmE2QWKit
-- New for lvm2 E2F (slice S1, E2F-QH2): the `E2` gadget kit of the front's arithmetic (wire, slots, `KS` link):
-- `C2` values from stream lanes, field gadgets on twin rows, sums, dots, `eq` tables, the `E2` sumcheck round with
-- its nonce lane. Generic in the stream offsets (reused by the S2GT circuit).


/-!
# The `E2` gadget kit

Every gadget is a `BM` program on `C2` values (two `K` cells, `LvmE2QGad`), built from the twin rows
`gE2mul`/`gE2lin` (`LvmE2QGad`, `LvmE2QBuild`):

* **stream scalars**: an `E2` scalar of the transcript is two `K` lanes `(re, im)`; at lane `q` it is the value
  `ld2 q = (kc q, kc (q + 1))` (no row); an `E2` challenge at answer lane `q` is `ld2 q` too (lanes 0–1 of the
  answer), its proof-of-work lane is `q + 2`;
* **field gadgets** (the `E3` template kit's names with a `2`): `g2Mul a b d = a·b + d`, `g2Add`, `g2One a = a + 1`,
  `g2Zero a = 0`, `g2Lin`, `mapB`, `g2Sum`, `g2Dot`, `g2EqTab` (`eqKernel`'s table), `g2Prod`;
* **`scRound2 q claim`**: one round of `V`'s `sumcheckD _ claim 3` (`roundPolyD 3 claim none`, then `sampleG`): the
  message `c₀, c₂` at lanes `q … q + 3`, the nonce at `q + 4`, the challenge at `q + 5` (PoW lane `q + 7`); the
  next claim `c₀ + r·(claim + c₂) + r²·c₂`. Rounds are `14` lanes apart (`5` header + `5` message + `4` answer).
* **`sc2 R q claim`**: `R` rounds from lane `q`; `sc2Pow R q`: their PoW lanes.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Values from the stream -/

/-- The `E2` scalar at lanes `q, q + 1`. -/
def ld2 (q : Nat) : C2 := ⟨kc q, kc (q + 1)⟩

/-- A `K` cell as an `E2` value (`im` a `K` zero cell `z`). -/
def kC2 (b z : Cell) : C2 := ⟨b, z⟩

/-! ## Field gadgets -/

/-- `a·b + d`. -/
def g2Mul (a b d : C2) : BM C2 := gE2mul a b d

/-- `a + k·b + k'`. -/
def g2Lin (k : FK) (k' : FE2) (a b : C2) : BM C2 := gE2lin k k' a b

/-- `a + b`. -/
def g2Add (a b : C2) : BM C2 := gE2lin 1 0 a b

/-- `a + 1`. -/
def g2One (a : C2) : BM C2 := gE2lin 0 1 a a

/-- `0` (`a + a`). -/
def g2Zero (a : C2) : BM C2 := gE2lin 1 0 a a

/-- The constant `k` (`a + a + k`). -/
def g2Const (k : FE2) (a : C2) : BM C2 := gE2lin 1 k a a

/-- `f` on every element, in order. -/
def mapB {α β : Type} (f : α → BM β) : List α → BM (List β)
  | [] => pure []
  | a :: as => f a >>= fun b => mapB f as >>= fun bs => pure (b :: bs)

/-- `s + c₀ + c₁ + …`. -/
def g2Sum : C2 → List C2 → BM C2
  | s, [] => pure s
  | s, c :: cs => g2Add s c >>= fun s' => g2Sum s' cs

/-- `acc + Σ a·b`. -/
def g2Dot : C2 → List (C2 × C2) → BM C2
  | acc, [] => pure acc
  | acc, (a, b) :: r => g2Mul a b acc >>= fun acc' => g2Dot acc' r

/-- `acc·x₀·x₁ ⋯` (`z` a zero). -/
def g2Prod (z : C2) : C2 → List C2 → BM C2
  | acc, [] => pure acc
  | acc, x :: xs => g2Mul acc x z >>= fun acc' => g2Prod z acc' xs

/-- One level of an `eq` table (`eqKernelF`'s step): `e·(1 + r)` for every `e`, then `e·r`. -/
def g2EqStep (z : C2) (tab : List C2) (r : C2) : BM (List C2) :=
  g2One r >>= fun r1 => mapB (fun e => g2Mul e r1 z) tab >>= fun lo =>
    mapB (fun e => g2Mul e r z) tab >>= fun hi => pure (lo ++ hi)

/-- **The `eq` table of a point** from `tab` (`[one]` for `eqKernelF`; `z` a zero). -/
def g2EqTab (z : C2) : List C2 → List C2 → BM (List C2)
  | tab, [] => pure tab
  | tab, r :: rs => g2EqStep z tab r >>= fun t => g2EqTab z t rs

/-- `gate·a = 0`, both coordinates (`gate` a `K` cell). -/
def g2Assert (a : C2) (gate : Cell) : BM Unit := assert0 a.re gate >>= fun _ => assert0 a.im gate

/-! ## The `E2` sumcheck -/

/-- The lanes of a sumcheck round (count 3): message `q`, nonce `q + 4`, answer `q + 5`, next round `q + 14`. -/
def roundLanes2 : Nat := 14

/-- **One round** at lane `q` of `V`'s `sumcheckD _ claim 3 [none]`: the challenge and the next claim
`polyEvalF [c₀, claim + c₂, c₂] r`. -/
def scRound2 (q : Nat) (claim : C2) : BM (C2 × C2) :=
  let c0 := ld2 q
  let c2 := ld2 (q + 2)
  let r := ld2 (q + 5)
  g2Add claim c2 >>= fun c1 => g2Mul c2 r c1 >>= fun t => g2Mul t r c0 >>= fun nc => pure (r, nc)

/-- **`R` rounds** from lane `q` (round `k` at `q + 14 k`): the challenges and the final claim. -/
def sc2 : Nat → Nat → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => scRound2 q claim >>= fun rc => sc2 R (q + roundLanes2) rc.2 >>= fun res =>
    pure (rc.1 :: res.1, res.2)

/-- The PoW lanes of `R` rounds from lane `q`. -/
def sc2Pow (R q : Nat) : List Nat := (List.range R).map fun k => q + roundLanes2 * k + 7

/-- The answer lanes (challenges) of `R` rounds from lane `q`. -/
def sc2Ans (R q : Nat) : List Nat := (List.range R).map fun k => q + roundLanes2 * k + 5

end Lvm.Q2

end ScopeLvmE2QWKit

section ScopeLvmE2QL
-- New for lvm2 E2F (slice S1, E2F-QH2): the `KS` link `KSlink` at `E2` (V's `LvmDecideE2.ksLinkD`, the `E2` twin of
-- `LvmQLinkArithKS.ksLinkGadget`/`ksGlueE14`): the challenges, the shift sumcheck from `0`, the four values, the
-- interval shift sums `pre(H)` (`LvmQLinkArithRows.preLevel`'s twelve rows per coordinate, on the `E2` kit), the
-- gated check; and the cells the link's claims need (`eq(λ, ·)`, the selector).


/-!
# The `KS` link at `E2` (`ksLinkG2`)

V's `ksLinkD hk xl rows` (`rows = contRowsF = [1, B) ∪ [K + 1, K + 32)`):

* `hk + 5` ground challenges (`ρ = kchal[0, hk)`, `λ = kchal[hk, hk + 5)`), answers `qa + 10 i` (nonce at
  `qa − 1 + 10 i`, PoW lane `qa + 2 + 10 i`);
* the shift sumcheck from `0` (`sc2 hk`, first message `qa + 10 hk + 49`); the four values `Y, in, M, X` after it;
* **the check** `gate·(f + Sc·Y + eqEval(ρ, ρ')·(in + M + sel·X)) = 0`, `Sc = pre(B − 1) + pre(K + 31) + pre(K)`
  (`contShiftF rows ρ ρ'`, `LvmQLinkArith.preCF`), `sel = Π_{j ≥ xl} ρ'_j` (`selXF`).

`KsLinkOut2` also carries `eq(λ, ·)` (32 values) for the link's claims.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build

/-- One coordinate of `preCF` (`LvmQLinkArith.preStep`; `LvmQLinkArithRows.preLevel`'s rows): from the tail's
`(pre, E, Pt)` to this level's, `h` the bound's bit. -/
def g2PreLevel (z : C2) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) : BM (C2 × C2 × C2) :=
  g2One y0 >>= fun l0 => g2One x0 >>= fun l1 =>
  g2Mul l0 x0 z >>= fun l2 => g2Mul y0 l1 z >>= fun l3 => g2Mul l0 l1 z >>= fun l4 => g2Mul y0 x0 z >>= fun l5 =>
  g2Add r.2.1 (if h then r.2.2 else z) >>= fun l6 =>
  g2Mul l3 r.1 z >>= fun l7 => g2Mul l2 l6 l7 >>= fun npre =>
  g2Mul l5 r.2.1 z >>= fun l9 => g2Mul l4 l6 l9 >>= fun nE =>
  g2Mul (if h then l5 else l4) r.2.2 z >>= fun nPt => pure (npre, nE, nPt)

/-- **`preCF xs ys H`**, the last coordinate first (`base = (0, 0, 1)`). -/
def g2PreRec (z : C2) : List C2 → List C2 → Nat → C2 × C2 × C2 → BM (C2 × C2 × C2)
  | x0 :: x, y0 :: y, H, base => g2PreRec z x y (H / 2) base >>= fun r => g2PreLevel z (H % 2 = 1) x0 y0 r
  | _, _, _, base => pure base

/-- `acc · eqEvalF xs ys = acc · Π (1 + x + y)`, one `lin` and one product per coordinate. -/
def g2EqEval (z : C2) : C2 → List C2 → List C2 → BM C2
  | acc, x :: xs, y :: ys => g2Lin 1 1 x y >>= fun f => g2Mul acc f z >>= fun acc' => g2EqEval z acc' xs ys
  | acc, _, _ => pure acc

/-- The `KS` link's outputs. -/
structure KsLinkOut2 where
  /-- The `hk + 5` challenges. -/
  kchal : List C2
  /-- The shift point `ρ'` (`hk`) and the sumcheck's final claim. -/
  shift : List C2
  final : C2
  /-- `Y, in, M, X`. -/
  vals : List C2
  /-- `eq(λ, ·)` (32 values). -/
  om : List C2
  /-- `selXF xl ρ'`. -/
  sel : C2

/-- The lanes of the link from its first answer lane `qa`: the shift sumcheck's first message, the four values. -/
def ksLinkQ1 (hk qa : Nat) : Nat := qa + 10 * hk + 49

/-- The values' lane. -/
def ksLinkQV (hk qa : Nat) : Nat := ksLinkQ1 hk qa + roundLanes2 * hk

/-- **V's `ksLinkD hk xl contRowsF`** at `E2`, `contRowsF = [1, B) ∪ [K + 1, K + 32)` (`B = spongeBlocks`,
`K = ksSplit + 399`), first answer lane `qa`, every check gated by `gate`. -/
def ksLinkG2 (hk xl B K qa : Nat) (gate : Cell) : BM KsLinkOut2 :=
  let kchal := (List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k => ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z => g2One z >>= fun one =>
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh =>
  let rho' := sh.1
  g2PreRec z rho rho' (B - 1) (z, z, one) >>= fun p1 =>
  g2PreRec z rho rho' (K + 31) (z, z, one) >>= fun p2 =>
  g2PreRec z rho rho' K (z, z, one) >>= fun p3 =>
  g2Add p1.1 p2.1 >>= fun s12 => g2Add s12 p3.1 >>= fun cs =>
  g2EqEval z one rho rho' >>= fun ee =>
  g2Prod z one (rho'.drop xl) >>= fun sel =>
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im =>
  g2Mul sel (vals.getD 3 default) im >>= fun inner =>
  g2Mul ee inner z >>= fun t1 =>
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs =>
  g2Add sh.2 rhs >>= fun e =>
  g2Assert e gate >>= fun _ =>
  g2EqTab z [one] (kchal.drop hk) >>= fun om =>
  pure ⟨kchal, rho', sh.2, vals, om, sel⟩

/-- The PoW lanes of the link. -/
def ksLinkPow (hk qa : Nat) : List Nat :=
  (List.range (hk + 5)).map (fun i => qa + 10 * i + 2) ++ sc2Pow hk (ksLinkQ1 hk qa)

end Lvm.Q2

end ScopeLvmE2QL
