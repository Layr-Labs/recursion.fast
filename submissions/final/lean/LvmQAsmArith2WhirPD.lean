-- Moved out of `LvmQAsmArith2WhirP` (lvm2 roll 8, wave L, L-W; a pure move): the configurations of phases 8–9
-- (`phByte`, `openU`, `pchOf`, `bitsDesc`, `cfgRec`, `cfgMain`), so that `LvmQAsmArith2` (the B program's Q_arith)
-- does not import the openings' proofs. Their static checks stay in `LvmQAsmArith2WhirP`.
import LvmQAsmArith2WhirL
import LvmQAsmArith2WhirBasis
import LvmQShapeB
import LvmQAsmArith2WhirG

/-! Merged from module `LvmQAsmArith2WhirD` (formerly its own file; content unchanged). -/
section
-- Moved out of `LvmQAsmArith2Whir` (lvm2 roll 8, wave L, L-W; a pure move): the definitions of phases 8–9's gadgets
-- (`stackGWG`, `stackGW`, `LayOk`, `StackOk`, `stackGZ`, `onCom`, `openG`, `claimsT`), so that the B program's
-- definitions do not wait for `LvmQAsmArith2WhirLS`'s proofs (a shorter build critical path). The proofs stay in
-- `LvmQAsmArith2Whir`. It imports `LvmQAsmArith2WhirOk` (`okb`, `adv_e_le`), which the typed HAR reads along this path.
/-! Merged from module `LvmQAsmArith2WhirOk` (formerly its own file; content unchanged). -/
section
-- Moved out of `LvmQAsmArith2WhirLS` (`okb`) and `LvmQAsmArith2WhirGS` (`adv_e_le`) (lvm2 roll 8, wave L, L-W; a pure
-- move): the two pointer/`Ok` lemmas that the typed HAR (`LvmQTypedHar*`) reads through the B program's definitions'
-- path, so that path need not import `LvmQAsmArith2WhirLS` (a shorter build critical path).
set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

variable {c : Ctx} {M : Mem}

theorem adv_e_le (p : Ptr) (δ : List Seg) : p.e ≤ (p.adv δ).e := Nat.le_add_right _ _

theorem okb {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr} (h : Lvm.QSig.Ok c M (m >>= f) p) :
    Lvm.QSig.Ok c M m p ∧ Lvm.QSig.Ok c M (f (m p).1) (p.adv (m p).2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1; rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

end Lvm.Har
end
/-! End of merged module `LvmQAsmArith2WhirOk`. -/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

/-- The first level's fold (`whirLevels`' `laneFolds`). -/
def SCfg.lf (C : SCfg) : Nat := (C.levels.head?.map (·.fold)).getD 0

/-- **One stacked opening, generic in its batching** (roll 7, CR-Q): `pre` runs first (`C_main`'s shape cell
and muxed claims), then the challenges, the batching powers (`n` claims), the target `tg`, the basis point's
copies, the basis `bg`, the levels. -/
def stackGWG {β : Type} (C : SCfg) (n : Nat) (pre : BM β) (tg : β → Nat → BM Cell)
    (bg : β → Nat → Nat → BM Cell) (zc oc g : Cell) : BM Unit := do
  let w ← pre
  let pc ← preloadG (chLanes C.g C.ood C.levels (C.U + 15))
  let sb ← ldEW (C.U + 5)
  let sp ← pows (Nat.clog 2 n) sb oc zc
  let tgt ← tg w sp
  let pt := (List.range C.nu).map fun k => ec (pc + k)
  let xb ← copiesG (pt.drop C.lf ++ pt.take C.lf)
  let bas ← bg w sp xb
  let zk ← const .K 0 g
  let q ← rdQ (C.U + 9) tgt
  levelsG C pc zc oc g zk.n bas C.levels 0 0 (C.U + 15) q []

/-- **One stacked opening** (see the module doc). -/
def stackGW (C : SCfg) (cl : List CClaim) (zc oc g : Cell) : BM Unit :=
  stackGWG C cl.length (pure ()) (fun _ sp => targetG cl sp zc) (fun _ sp xb => basisG C.nu cl sp xb zc oc g) zc oc g

/-- **The static layout checks of one stacked opening** (stream lanes below `T`). -/
def LayOk (C : SCfg) (T : Nat) : Bool :=
  lvOk C T C.levels 0 0 (C.U + 15) && (chLanes C.g C.ood C.levels (C.U + 15)).all (fun v => decide (v + 2 < T)) &&
    decide (C.U + 20 < T) && decide (C.lf ≤ C.nu)

/-- **The static checks of one stacked opening**: the layout and the claims' shapes. -/
def StackOk (C : SCfg) (cl : List CClaim) (T : Nat) : Bool := LayOk C T && ClaimsWF C.nu cl

section Z

open Lvm.QShape Lvm.Shape

/-- **`C_main`'s stacked opening in both shapes**: the shape cell `σ'` and the muxed claims (`pre`), the target
over the muxed values, the basis over the muxed point `x^σ` (`basisZ`). -/
def stackGZ (C : SCfg) (cl : List CClaim) (mb : List Cell) (zc oc g : Cell) : BM Unit :=
  stackGWG C cl.length
    (do
      let σ ← sigmaG mb zc
      let zs ← zClaimsG σ zc oc cl
      pure (σ, zs))
    (fun w sp => targetG (w.2.map (·.1)) sp zc)
    (fun w sp xb => do
      let ms ← muxPtG w.1 xb (List.range CMain.nu20)
      let xs ← copiesG ms
      basisZ w.2 sp xs zc oc w.1)
    zc oc g

end Z

/-- The claims of one commitment. -/
def onCom (cs : List CClaim) (com : Com) : List CClaim := cs.filter fun cc => cc.com == com

/-- **Phase 9** (M′, lvm2 roll 11 `S2GM`: the child has no `C_rec`, so no `C_rec` opening): `C_main`'s stacked
opening; with `zon` (the record has a small shape, `P20`) in both shapes (`stackGZ`, the child's shape cell from
`n' − 1`'s bits `mb`). -/
def openG (Cm : SCfg) (zon : Bool) (cs : List CClaim) (mb : List Cell) (zc oc g : Cell) : BM Unit := do
  if zon then stackGZ Cm (onCom cs .main) mb zc oc g else stackGW Cm (onCom cs .main) zc oc g

/-- The claims with their tails (the cells' closed forms, `tailC`). -/
def claimsT (M : Mem) (cs : List CClaim) : List (Com × BlockClaim × FE) :=
  cs.map fun cc => (cc.com, (cc.val M).2, Lvm.QShape.tailC M cc)

end Lvm.Har
end
/-! End of merged module `LvmQAsmArith2WhirD`. -/

set_option autoImplicit false

namespace Lvm.Har

open Lvm

/-- The byte offset of phase `ph`'s first trace entry. -/
def phByte (p : Params) (ph : Phase) : Nat := ((phaseFirst p).find? (·.1 == ph)).elim 0 (·.2.2)

/-- The start lane of phase 9 (M′, lvm2 roll 11 `S2GM`: no `C_rec`, so `C_main`'s opening is the `openMain`
phase, right after phase 7, which leaves four scalars pending). -/
def openU (p : Params) : Nat := (phByte p .openMain + 96) / 8

/-- Position chunks: `2^⌊log t⌋`, then the rest rounded up to a power of two. -/
def pchOf (t : Nat) : List Nat :=
  if 2 ^ Nat.log2 t = t then [Nat.log2 t] else [Nat.log2 t, Nat.clog 2 (t - 2 ^ Nat.log2 t)]

/-- The binary digits of `n < 64`, high first. -/
def bitsDesc (n : Nat) : List Nat := (List.range 6).reverse.filter fun b => n.testBit b

/-- `C_rec`'s opening (B1; dead at M′, where `recLevels = []`: kept for the bus path's statements). -/
def cfgRec (p : Params) (pb pw : Nat → Nat) : SCfg :=
  ⟨p.recLevels, p.nuRec, openU p, pb, fun i => pchOf (p.recLevels.getD i default).t,
    fun i => bitsDesc (p.recLevels.getD i default).kappa, p.grind, p.recOod, pw⟩

/-- `C_main`'s opening (M′: the only one; opening `i` is `C_main`'s level `i`). -/
def cfgMain (p : Params) (pb pw : Nat → Nat) : SCfg :=
  ⟨p.mainLevels, p.nuMain, openU p, pb, fun i => pchOf (p.mainLevels.getD i default).t,
    fun i => bitsDesc (p.mainLevels.getD i default).kappa, p.grind, p.mainOod, pw⟩

end Lvm.Har
