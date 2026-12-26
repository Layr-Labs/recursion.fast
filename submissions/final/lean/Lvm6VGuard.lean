import Lvm6VTwF
import Lvm6VPhiChkQ
import Lvm6VPhiChkG
import Lvm6NodeBits
import Lvm6NodeGuardC
import Lvm6NodeKS
import Lvm6NodeMaps
import Lvm6Chk
import Lvm6NodeAsmChk
import Lvm6LayOkF
import Lvm6GspRows
import Lvm6VPhiReg
import Lvm6NodeLayF
import Lvm6NodeLay

section
-- Lvm6VTwFPhi
-- New for lvm6 (ST-4; additive; moved into `lean/` at V1c4, used by `Lvm6VGuard.VSF6_eq` with `phiChk_ok`):
-- `F_VS` with `hpt` weakened to `PhiOk P.eval …`. `Lvm6VTwF`'s statements are unchanged; `F_VS` is `F_VS_phi` at
-- `fun x => phiOk_pt (hpt x)`. C1: `MAOK` restated (see `Lvm6VTwF`); every theorem takes `hM : sh.M = P17.M`
-- (PORT17 L1; was `P18.M`).

/-!
# The fast decision under `PhiOk`

* `tw_rest6_phi`, `tw_prog6_phi`, `F_eq_phi`, **`F_VS_phi`**: `Lvm6VTwF`'s `tw_rest6`, `tw_prog6`, `F_eq`, `F_VS`
  with `hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay` (argument order unchanged).
* `F_VS_of_phi`: `F_VS` again, from `F_VS_phi` (the reference route through `ptCheck`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

theorem tw_rest6_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesV inst) sh x c0.dec) (fRest6 inst P sh x c0) := by
  unfold rest6 fRest6
  refine tw_bindRA (tw_treePh sh x) (hMA.tree sh x) fun t ht => ?_
  refine tw_bindRA (tw_spongePhase6 sh x) (hMA.sponge sh x) fun s hs => ?_
  refine tw_bindRA (tw_typedPhase6X sh (inst x) (hlay x) (hreg x) (hpt x)) (hMA.typed sh x) fun ty hty => ?_
  show TwinF id ((batchJ (phasesV inst) sh [t.dec.slices, s.dec.slices]
    (stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec))) >>= fun cl => Whir.whirP cl) _
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  have hring := tw_ringPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))
  refine tw_bindRA hring (hMA.ring sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesV inst) sh vk x) (fProg6 inst P sh (hdrView sh x)) := by
  unfold prog6 fProg6
  exact tw_bindRA (tw_commit6 sh) (hMA.commit sh) fun c0 h0 => tw_rest6_phi inst P hlay hpt hreg hMA sh hM _ c0 h0

/-- **`F` is the decision of `prog6`**, the evaluator by `PhiOk` (`F_eq` with `hpt` weakened). -/
theorem F_eq_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    F inst P sh π acc = F6 (phasesV inst) sh vk π acc := by
  unfold F F6
  rw [replay_eq, ← List.map_reverse, ← hdrBytes_eq]
  have h := tw_prog6_phi inst P hlay hpt hreg hMA sh hM vk (hdrBytes sh π) π acc.reverse
  revert h
  generalize fProg6 inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phasesV inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-- **`V_S` with `F` is ASM's `VSasm`**, the evaluator by `PhiOk` (`F_VS` with `hpt` weakened; same argument order). -/
theorem F_VS_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (c : Digest) (π : Proof) :
    VS6 (toV sh) (F inst P sh) vk c π = VSasm (phasesV inst) sh vk c π := by
  unfold VSasm
  rw [show F inst P sh = F6 (phasesV inst) sh vk from funext fun π' => funext fun acc =>
    F_eq_phi inst P hlay hpt hreg hMA sh hM vk π' acc]

/-- `F_VS` through `F_VS_phi` (`phiOk_pt` gives `PhiOk` from `ptCheck`). -/
theorem F_VS_of_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (c : Digest) (π : Proof) :
    VS6 (toV sh) (F inst P sh) vk c π = VSasm (phasesV inst) sh vk c π :=
  F_VS_phi inst P hlay (fun x => phiOk_pt (hpt x)) hreg hMA sh hM vk c π

end Lvm6.V

end

section
-- Lvm6GspGrd
-- New for lvm6 (GSP, guard speed): GRD's `grdB` with its template walks in one pass each. `wfB` took `tw .K`,
-- `tw .E` of every block twice (the template walk's arguments and `Ptr.advBs`) and advanced the row pointer through
-- a one-segment list; `noE3B` builds `List.range n` per row. The twins count by matching (`Lvm6GspRows`). No
-- statement changes.

/-!
# `grdBH` (`grdB`)

* `advR` (**`advR_eq`**), `typeOkF` (**`typeOkF_eq`**), `rowOkH` (**`rowOkH_eq`**: `rowOkC` at counters), `tplOkLH`,
  `blocksOkLH` (**`blocksOkLH_eq`**), `wfBH`
  (**`wfBH_eq : wfBH Q = wfB Q`**).
* `argsKH` (**`argsKH_eq : argsKH r.args n = argsKB r n`**), `rowNoE3BH`, `noE3BH` (**`noE3BH_eq`**).
* `twinsTplH`, `twinsOkBH` (**`twinsOkBH_eq`**): the twin check by matching.
* **`grdBH_eq : grdBH Ti c = grdB Ti c`**.
* The auxiliary rows once: `auxOkX` (**`auxOkX_eq`**), **`okBX_eq : okBX lay Q = (lay.okB Q && auxN lay.aux)`**;
  `tplOkLN`, `blocksOkLN`, `wfBN` (**`wfBN_eq : wfBN Q = (wfBH Q && noE3Rows Q)`**: one walk of the templates);
  `grdBX` (`grdBH` without `auxN`, `wfBN` for `wfBH`, `noE3Rows`), **`grdB_of_grdBX : auxN Ti.lay.aux = true → grdBX Ti c = true → grdB Ti c = true`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6.Node.Dep
open Lvm6.Ty (TInst6)

/-! ## `wfB` -/

/-- The pointer after one row. -/
def advR (c : Ptr) (r : Row) : Ptr := ⟨c.k + wF .K r, c.e + wF .E r⟩

theorem advR_eq (c : Ptr) (r : Row) : advR c r = c.adv [.row r] := by
  simp [advR, Ptr.adv, segsW, Seg.w, wF_eq]

/-- `cl τ` from its two values. -/
def clAt (k e : ℕ) : Ty → ℕ
  | .K => k
  | .E => e

/-- Every operand is a `K` cell (`ts.all (· == .K)` on the operands' memories). -/
def allK : List Addr → Bool
  | [] => true
  | a :: as => (match a.ty with | .K => true | .E => false) && allK as

theorem allK_eq : ∀ as : List Addr, allK as = (as.map (·.ty)).all (· == .K)
  | [] => rfl
  | a :: as => by
    rw [allK, allK_eq as, List.map_cons, List.all_cons]
    cases a.ty <;> rfl

/-- `Row.typeOk` without the list of memories (but for `loadE`, `readd`). -/
def typeOkF (r : Row) : Bool :=
  match r.op with
  | .muladd => r.args.length == 3 && (r.ty == .E || allK r.args)
  | .lin .. => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .assert0 => r.args.length == 2
  | .loadE => r.args.map (·.ty) == [.K, .K, .K] && r.ty == .E
  | .fixmul => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .readd .. => r.args.map (·.ty) == [.K]
  | .e2 f _ => r.args.length == f.arity && allK r.args && r.ty == .K

theorem typeOkF_eq (r : Row) : typeOkF r = r.typeOk := by
  obtain ⟨op, ty, args⟩ := r
  cases op <;> simp only [typeOkF, Row.typeOk, allK_eq, List.length_map]

/-- `rowOkC` at the cells `clAt k e` defined before the row. -/
def rowOkH (k e : ℕ) (dims : List ℕ) (tK tE : ℕ) (r : Row) : Bool :=
  typeOkF r &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (twOf tK tE a.ty) < clAt k e a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ clAt k e r.ty)
  | _ => true

theorem rowOkH_eq (p c : Ptr) (dims : List ℕ) (tK tE : ℕ) (r : Row) :
    rowOkH (p.k + c.k) (p.e + c.e) dims tK tE r = rowOkC (fun τ ↦ p.at τ + c.at τ) dims (twOf tK tE) r := by
  have e : clAt (p.k + c.k) (p.e + c.e) = fun τ ↦ p.at τ + c.at τ := by
    funext τ
    cases τ <;> rfl
  simp only [rowOkH, rowOkC, typeOkF_eq, e]
  rfl

/-- `tplOkL`, the cells defined before the row as two counters (from `p`). -/
def tplOkLH (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs => rowOkH k e dims tK tE r && tplOkLH dims tK tE (k + wF .K r) (e + wF .E r) rs

theorem tplOkLH_eq (p : Ptr) (dims : List ℕ) (tK tE : ℕ) :
    ∀ (c : Ptr) (rs : List Row), tplOkLH dims tK tE (p.k + c.k) (p.e + c.e) rs = tplOkL p dims tK tE c rs
  | _, [] => rfl
  | c, r :: rs => by
    rw [tplOkLH, tplOkL, rowOkH_eq, ← advR_eq, ← tplOkLH_eq p dims tK tE (advR c r) rs]
    simp only [advR, Nat.add_assoc]

/-- `blocksOkL`, each block's counts once. -/
def blocksOkLH : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLH B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLH ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs

theorem blocksOkLH_eq : ∀ (p : Ptr) (bs : List Block), blocksOkLH p bs = blocksOkL p bs
  | _, [] => rfl
  | p, B :: bs => by
    have e : (⟨p.k + B.tw .K * B.size, p.e + B.tw .E * B.size⟩ : Ptr) = p.advBs [B] := by simp [Ptr.advBs]
    have h := tplOkLH_eq p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl
    simp only [Nat.add_zero] at h
    simp only [blocksOkLH, blocksOkL, cntF_eq, h, e, blocksOkLH_eq _ bs]

/-- **`wfB`, the counts in one pass.** -/
def wfBH (Q : Program) : Bool := blocksOkLH ⟨Q.nInK, Q.nInE⟩ Q.blocks

theorem wfBH_eq (Q : Program) : wfBH Q = wfB Q := blocksOkLH_eq _ _

/-! ## `noE3B` -/

/-- Operands `0 … n-1` of `as` are `K` cells (past the end: the default operand, a `K` cell). -/
def argsKH : List Addr → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => true
  | a :: as, n + 1 => a.ty == .K && argsKH as n

theorem argsKH_getD : ∀ (as : List Addr) (n : ℕ),
    argsKH as n = (List.range n).all fun k ↦ (as.getD k default).ty == .K
  | as, 0 => by cases as <;> rfl
  | [], n + 1 => by
    rw [argsKH, eq_comm, List.all_eq_true]
    intro _ _
    rfl
  | a :: as, n + 1 => by
    rw [argsKH, argsKH_getD as n, List.range_succ_eq_map, List.all_cons, List.all_map]
    rfl

theorem argsKH_eq (r : Row) (n : ℕ) : argsKH r.args n = argsKB r n := argsKH_getD r.args n

/-- `rowNoE3B` with `argsKH`. -/
def rowNoE3BH (r : Row) : Bool :=
  match r.op with
  | .muladd => argsKH r.args 3 && r.ty == .K
  | .lin _ _ => argsKH r.args 2 && r.ty == .K
  | .assert0 => argsKH r.args 2
  | .fixmul => argsKH r.args 2 && r.ty == .K
  | .e2 .mul false => argsKH r.args 6 && r.ty == .K
  | .e2 (.lin _ _ _) false => argsKH r.args 4 && r.ty == .K
  | _ => true

theorem rowNoE3BH_eq (r : Row) : rowNoE3BH r = rowNoE3B r := by
  obtain ⟨op, ty, args⟩ := r
  rcases op with _ | _ | _ | _ | _ | _ | ⟨f, h⟩
  all_goals try (simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]; done)
  cases f <;> cases h <;> simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]

theorem rowNoE3BH_fun : rowNoE3BH = rowNoE3B := funext rowNoE3BH_eq

/-- **`noE3B`, without index lists.** -/
def noE3BH (Q : Program) (lay : Lay) : Bool :=
  Q.blocks.all (fun B ↦ B.tpl.all rowNoE3BH) &&
    lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1

theorem noE3BH_eq (Q : Program) (lay : Lay) : noE3BH Q lay = noE3B Q lay := by
  simp only [noE3BH, noE3B, rowNoE3BH_fun]

/-! ## `twinsOk` -/

/-- `twinsTpl` by matching on the row (no `Option` of the twin built per row). -/
def twinsTplH : List Row → Bool
  | [] => true
  | [r] =>
    match r.op with
    | .e2 _ _ => false
    | _ => true
  | r :: r' :: rs =>
    match r.op with
    | .e2 f false => r'.op == .e2 f true && r'.args == r.args && r'.ty == r.ty && twinsTplH rs
    | .e2 _ true => false
    | _ => twinsTplH (r' :: rs)

theorem twinsTplH_eq : ∀ rs : List Row, twinsTplH rs = twinsTpl rs
  | [] => rfl
  | [r] => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h => cases h <;> rfl
    | _ => rfl
  | r :: r' :: rs => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h =>
      cases h
      · simp [twinsTplH, twinsTpl, Op.twin?, twinsTplH_eq rs]
      · rfl
    | _ => simp [twinsTplH, twinsTpl, Op.twin?, Op.isHi, twinsTplH_eq (r' :: rs)]

/-- **`Program.twinsOk`** with `twinsTplH`. -/
def twinsOkBH (Q : Program) : Bool := Q.blocks.all fun B ↦ twinsTplH B.tpl

theorem twinsOkBH_eq (Q : Program) : twinsOkBH Q = twinsOkB Q := by
  simp only [twinsOkBH, twinsOkB, Program.twinsOk, twinsTplH_eq]

/-! ## The auxiliary rows walked once for `okB` and `noE3B` -/

theorem all_and2 {α : Type} (l : List α) (p q : α → Bool) :
    (l.all fun x ↦ p x && q x) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, List.all_cons, ih]
    cases p a <;> cases q a <;> simp

/-- `noE3B`'s auxiliary part. -/
def auxN (As : List ABlk) : Bool :=
  As.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1

theorem auxN_cons (A : ABlk) (As : List ABlk) :
    auxN (A :: As) = ((A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1) && auxN As) := rfl

theorem and_shuffle (a n c r m : Bool) : ((a && n) && c && (r && m)) = ((a && c && r) && (n && m)) := by
  cases a <;> cases n <;> cases c <;> cases r <;> cases m <;> rfl

theorem and_pull (x a n : Bool) : (x && (a && n)) = ((x && a) && n) := by
  cases x <;> cases a <;> cases n <;> rfl

theorem and_swap_right (p n y : Bool) : ((p && n) && y) = ((p && y) && n) := by
  cases p <;> cases n <;> cases y <;> rfl

/-- `auxOkH` and `auxN` in one walk of the auxiliary rows. -/
def auxOkX (G : ℕ → List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    (let m := 2 ^ A.l - 1
     A.rows.all fun r ↦ r.ops.all fun e ↦
      (decide (e.1 < 4) && aopFitsM m e.2.1) && (isKB e.2.2 && aopNoE3B e.2.1)) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkX G (k + 1) As

theorem auxOkX_eq (G : ℕ → List XChunk) :
    ∀ (k : ℕ) (As : List ABlk), auxOkX G k As = (auxOkH G k As && auxN As)
  | _, [] => rfl
  | k, A :: As => by
    rw [auxOkX, auxOkX_eq G (k + 1) As, auxOkH, auxN_cons]
    simp only [all_and2]
    exact and_shuffle _ _ _ _ _

/-- **`Lay.okB` and `noE3B`'s auxiliary part**, the auxiliary rows walked once. -/
def okBX (lay : Lay) (Q : Program) : Bool :=
  let G := grpX lay.xs
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkH lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkX (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOkH lay.cst lay.nInK lay.blocks Q.blocks

theorem okBX_eq (lay : Lay) (Q : Program) : okBX lay Q = (lay.okB Q && auxN lay.aux) := by
  rw [← okBH_eq]
  simp only [okBX, okBH, auxOkX_eq]
  rw [and_pull _ _ (auxN lay.aux)]
  repeat rw [and_swap_right _ (auxN lay.aux)]

/-! ## `grdB` -/

/-- **`grdB`, its walks in one pass each.** -/
def grdBH (Ti : TInst6) (c : CellPar) : Bool :=
  wfBH Ti.Q && twinsOkBH Ti.Q && noE3BH Ti.Q Ti.lay && streamCellsB Ti c && sigCellsB Ti c

theorem grdBH_eq (Ti : TInst6) (c : CellPar) : grdBH Ti c = grdB Ti c := by
  rw [grdBH, grdB, wfBH_eq, twinsOkBH_eq, noE3BH_eq]

/-- `noE3B`'s template part. -/
def noE3Rows (Q : Program) : Bool := Q.blocks.all fun B ↦ B.tpl.all rowNoE3BH

theorem and_swap4 (a n r m : Bool) : ((a && n) && (r && m)) = ((a && r) && (n && m)) := by
  cases a <;> cases n <;> cases r <;> cases m <;> rfl

/-- `tplOkLH` and `rowNoE3BH` in one walk. -/
def tplOkLN (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs =>
    (rowOkH k e dims tK tE r && rowNoE3BH r) && tplOkLN dims tK tE (k + wF .K r) (e + wF .E r) rs

theorem tplOkLN_eq (dims : List ℕ) (tK tE : ℕ) :
    ∀ (k e : ℕ) (rs : List Row), tplOkLN dims tK tE k e rs = (tplOkLH dims tK tE k e rs && rs.all rowNoE3BH)
  | _, _, [] => rfl
  | k, e, r :: rs => by
    rw [tplOkLN, tplOkLH, List.all_cons, tplOkLN_eq dims tK tE _ _ rs, and_swap4]

/-- `blocksOkLH` and `noE3Rows` in one walk. -/
def blocksOkLN : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLN B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLN ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs

theorem blocksOkLN_eq : ∀ (p : Ptr) (bs : List Block),
    blocksOkLN p bs = (blocksOkLH p bs && bs.all fun B ↦ B.tpl.all rowNoE3BH)
  | _, [] => rfl
  | p, B :: bs => by
    simp only [blocksOkLN, blocksOkLH, List.all_cons, tplOkLN_eq, blocksOkLN_eq _ bs, and_swap4]

/-- **`wfB` and `noE3B`'s template part**, one walk of the templates. -/
def wfBN (Q : Program) : Bool := blocksOkLN ⟨Q.nInK, Q.nInE⟩ Q.blocks

theorem wfBN_eq (Q : Program) : wfBN Q = (wfBH Q && noE3Rows Q) := blocksOkLN_eq _ _

/-- **`grdB` but `noE3B`'s auxiliary part** (`auxN`, walked by `okBX`), the templates walked once for `wfB` and
`noE3B`. -/
def grdBX (Ti : TInst6) (c : CellPar) : Bool :=
  wfBN Ti.Q && twinsOkBH Ti.Q && streamCellsB Ti c && sigCellsB Ti c

theorem grdB_of_grdBX {Ti : TInst6} {c : CellPar} (ha : auxN Ti.lay.aux = true) (h : grdBX Ti c = true) :
    grdB Ti c = true := by
  rw [← grdBH_eq]
  simp only [auxN] at ha
  simp only [grdBX, grdBH, wfBN_eq, noE3BH, noE3Rows, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.1.1.2, ha⟩, h.1.2⟩, h.2⟩

end Lvm6.Gsp

end

section
-- Lvm6GspAsm
-- New for lvm6 (GSP, guard speed): NODE5b's `asmB6` with `Q.cells .K` from the prefix sums and the blocks' `tw .K` in one pass each
-- (`Lvm6GspRows`): `asmB6` computed `Q.cells .K` twice and `readdChk6F` mapped every block through `Block.tw`
-- (about 190 ms a pass over the deployed program's rows). No statement changes.

/-!
# `asmB6H` (`asmB6`, the Bool of `asmChk6`)

* `allRk`, `anyRk` (**`allRk_eq`**, **`anyRk_eq`**: the walk with the running rank is the indexed `all`/`any` at
  `Block.rank`); `linOkK`, `aliasInstK`, `rdReaddK` (**`rdReaddK_eq`**), `rdRowK`,
  `readdChkK` (**`readdChkK_eq : readdChkK = readdChkP`**).
* **`asmB6H_eq : asmB6H Ti = (asmChk6 Ti).b`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Loop Lvm.Typed Lvm6.Node Lvm6.Node.Asm
open Lvm6.Ty (TInst6)

/-! ## The template walk with the running rank -/

/-- `f` at every row and its rank among the `K` writers (from `k`), the rank counted along the walk. -/
def allRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => true
  | r :: rs, k => f r k && allRk f rs (k + wF .K r)

theorem rank_succ {B : Block} {n : ℕ} {r : Row} {rs : List Row} (h : B.tpl.drop n = r :: rs) :
    B.rank .K (n + 1) = B.rank .K n + r.w .K := by
  have hr : B.tpl[n]? = some r := by rw [← List.head?_drop, h, List.head?_cons]
  rw [Block.rank, Block.rank, List.take_add_one, hr, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

theorem allRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    allRk f rs (B.rank .K n) = (rs.zipIdx n).all fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [allRk, List.zipIdx_cons, List.all_cons, wF_eq, ← rank_succ h, allRk_drop f B rs (n + 1) h']

/-- **The walk is the indexed `all` at `Block.rank`.** -/
theorem allRk_eq (f : Row → ℕ → Bool) (B : Block) :
    allRk f B.tpl 0 = B.tpl.zipIdx.all fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := allRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h

/-- `f` at some row and its rank among the `K` writers (from `k`), the rank counted along the walk. -/
def anyRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => false
  | r :: rs, k => f r k || anyRk f rs (k + wF .K r)

theorem anyRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    anyRk f rs (B.rank .K n) = (rs.zipIdx n).any fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [anyRk, List.zipIdx_cons, List.any_cons, wF_eq, ← rank_succ h, anyRk_drop f B rs (n + 1) h']

theorem anyRk_eq (f : Row → ℕ → Bool) (B : Block) :
    anyRk f B.tpl 0 = B.tpl.zipIdx.any fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := anyRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h

/-- `linOkP`'s test of one row at its rank `rk` (`j` the loop index of `jf`). -/
def linRowK (cs : ℕ → Option Lvm.FK) (st tw jf a e : ℕ) (j : List ℕ) (r : Row) (rk : ℕ) : Bool :=
  match r.op, r.args with
  | .lin k k', [α₀, α₁] =>
    r.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
      st + tw * jf + rk == a &&
      [1, 2, 3, 4].any fun l ↦ decide (l ≤ e) && k == Lvm.Loop.Build.gpow l + 1 &&
        cs (α₀.at j) == some (Lvm.Loop.Build.gpow (e - l))
  | _, _ => false

/-- `linOkP`, the template walked with its running rank. -/
def linOkK (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) : Bool :=
  anyRk (linRowK cs st tw jf a e (unflat B.dims jf)) B.tpl 0

theorem linOkK_eq (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) :
    linOkK cs B st tw jf a e = linOkP cs B st tw jf a e := by
  simp only [linOkK, linOkP, anyRk_eq]
  rfl

/-- `o == some (g^e)`, the power only when `o` is a value. -/
def eqGpow (o : Option Lvm.FK) (e : ℕ) : Bool :=
  match o with
  | some v => v == Lvm.Loop.Build.gpow e
  | none => false

theorem eqGpow_eq (o : Option Lvm.FK) (e : ℕ) : eqGpow o e = (o == some (Lvm.Loop.Build.gpow e)) := by
  cases o <;> simp [eqGpow]

/-- `aliasInstP` with `linOkK` and `eqGpow`. -/
def aliasInstK (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (Bq : Block) (st twq jf a c e : ℕ) : Bool :=
  decide (e < cK) && (cs e).isNone && (cs c).isNone && wk c == wk e &&
    (eqGpow (cs a) e || linOkK cs Bq st twq jf a e)

/-- `rdReaddP` with `aliasInstK`. -/
def rdReaddK (_Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block) (st tw twq rk : ℕ)
    (r : Row) (src : CSrc) : Bool :=
  r.ty == .K && (r.args.getD 0 default).ty == .K &&
    match src with
    | .alias tgt => decide (tgt.length = B.size) && tgt.zipIdx.all fun x ↦
        aliasInstK cs wk cK Bq st twq x.2 ((r.args.getD 0 default).at (unflat B.dims x.2)) (st + tw * x.2 + rk) x.1
    | _ => false

theorem rdReaddK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block)
    (st tw twq rk : ℕ) (r : Row) (src : CSrc) :
    rdReaddK Ti cs wk cK B Bq st tw twq rk r src = rdReaddP Ti cs wk cK B Bq st tw twq rk r src := by
  simp only [rdReaddK, rdReaddP, aliasInstK, aliasInstP, linOkK_eq, eqGpow_eq]
  rfl

/-- `rdRowP` at the row's rank `k`. -/
def rdRowK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B : Block) (b : ℕ) (Bq : Block)
    (st tw twq : ℕ) (r : Row) (k : ℕ) : Bool :=
  match r.op with
  | .readd _ _ => rdReaddK Ti cs wk cK B Bq st tw twq k r ((Ti.lay.blocks.getD b default).srcK.getD k default)
  | _ => true

/-- `readdChkP`, each template walked with its running rank. -/
def readdChkK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) : Bool :=
  Ti.Q.blocks.zipIdx.all fun bx ↦
    allRk (rdRowK Ti cs wk cK bx.1 bx.2 (Ti.Q.blk bx.2) (stf bx.2) (twf bx.2) (twf bx.2)) bx.1.tpl 0

theorem readdChkK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) :
    readdChkK Ti cs wk cK stf twf = readdChkP Ti cs wk cK stf twf := by
  simp only [readdChkK, readdChkP, rdBlkP, allRk_eq, rdRowK, rdReaddK_eq]
  rfl

/-! ## `asmB6` -/

/-- **`asmB6`**: the cell count once, the blocks' `tw .K` by `twF`, the templates walked with the rank. -/
def asmB6H (Ti : TInst6) : Bool :=
  let tws := Ti.Q.blocks.map (twF .K)
  let ps := stPsW Ti.Q tws
  let twA := tws.toArray
  let cK := ps.getD Ti.Q.blocks.length 0
  decide (cK < 2 ^ 64 - 1) && decide (Dep.sbC + 2 ^ 16 ≤ cK) &&
    readdChkK Ti (cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray))) (wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)
      cK (stOf Ti.Q ps) (fun b ↦ twA.getD b 0)

theorem asmB6H_eq (Ti : TInst6) : asmB6H Ti = (asmChk6 Ti).b := by
  have hc : (stPsW Ti.Q (Ti.Q.blocks.map (·.tw .K))).getD Ti.Q.blocks.length 0 = Ti.Q.cells .K := cells_stOf Ti.Q
  simp only [asmB6H, asmChk6, Lvm6.Node.Chk.ofBool, asmB6, twF_fun, hc, readdChk6F, readdChk6F.readdGo,
    readdChk6F.readdGo2, readdChkK_eq]

end Lvm6.Gsp

end

section
-- Lvm6GspKS
-- New for lvm6 (GSP, guard speed): KSA's `ksAliasB` and PHIV's `regsOkB` at run time.
-- `ksAliasB` looks each alias cell's word up through `Lay.wordK` (a scan of the blocks with `List.getD`, twice per
-- cell) and its constant through `Lay.cst?` (the constant regions' list lengths per cell); the twin reads NODE3's
-- owners list and the constants as arrays (`wordKO_eq`, `cstOfA_eq`). `regsOkB` walks every `com` word through
-- `regW6`'s region search. The `com` and `σ` conjuncts hold on every instance whose maps are `regW6`'s
-- (`MapsReg`, a field of `TyBase6`) and whose regions are disjoint (`regW6_affine`), so the twin checks `yDisjB`
-- in their place and the implication `regsOkB_of_regsOkBH` takes `MapsReg`. No statement changes.

/-!
# `ksAliasBH` (`ksAliasB`) and `regsOkBH` (`regsOkB`)

* `ksCellP`, `ksAliasPP`: `ksCellB`, `ksAliasPB` with the constants and the words as arguments (`rfl` at
  `Lay.cst?`, `Lay.wordK`); **`ksAliasBH_eq : ksAliasBH Ti = (ksAliasChk Ti).b`**.
* `regAffB_regW6`: with disjoint regions, `regAffB` holds of `regW6` at every source.
  **`regsOkB_of_regsOkBH : MapsReg Ti → regsOkBH Ti = true → regsOkB Ti = true`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Typed Lvm6.Node.Dep Lvm6.Node.Asm
open Lvm6.Ty (TInst6)
open Lvm6.KSP (KSParams)

/-! ## `ksAliasB` -/

/-- `ksCellB`, the constants `cs` and the words `wk` given (the word once). -/
def ksCellP (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (n t : ℕ) : Bool :=
  let y := wk n
  (cs n).isNone && decide (Ti.src? y = some .ks) && decide (Ti.ksW y = t)

/-- `ksAliasPB`, the constants and the words given. -/
def ksAliasPP (P : KSParams) (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) : Bool :=
  P.fams.all fun f ↦ (List.range f.rows).all fun r ↦ (List.range f.w).all fun l ↦
    ksCellP Ti cs wk (f.c0 + f.w * r + l) (f.tgt r l)

theorem ksAliasPP_orig (P : KSParams) (Ti : TInst6) :
    ksAliasPP P Ti Ti.lay.cst? Ti.lay.wordK = ksAliasPB P Ti := rfl

/-- **`ksAliasB`, the owners list and the constants as arrays** (built once). -/
def ksAliasBH (Ti : TInst6) : Bool :=
  ksAliasPP ksP Ti (cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray))) (wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)

theorem ksAliasBH_eq (Ti : TInst6) : ksAliasBH Ti = (ksAliasChk Ti).b := by
  have e : (ksAliasChk Ti).b = ksAliasPB ksP Ti := by simp only [ksAliasChk, ksAliasB, Lvm6.Node.Chk.ofBool]
  rw [e, ← ksAliasPP_orig, ksAliasBH, cstOfA_eq, wordKO_eq]

/-! ## `regsOkB` -/

theorem regAffB_regW6 (tgt : YReg → ℕ) {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) (s : YSrc) :
    Lvm6.V.regAffB Ti s (regW6 tgt Ti.lay s) = true := by
  simp only [Lvm6.V.regAffB, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq]
  intro reg hreg
  by_cases hs : reg.src = s
  · right
    intro i hi
    have h0 := regW6_affine tgt hd hreg hs (i := 0) (Nat.two_pow_pos _)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [regW6_affine tgt hd hreg hs hi, h0]
  · exact Or.inl hs

/-- **`regsOkB` on an instance with `regW6`'s maps**: the regions disjoint, `ks` checked word by word. -/
def regsOkBH (Ti : TInst6) : Bool := yDisjB Ti.lay.yregs && Lvm6.V.regAffB Ti .ks Ti.ksW

theorem regsOkB_of_regsOkBH {Ti : TInst6} (hM : MapsReg Ti) (h : regsOkBH Ti = true) :
    Lvm6.V.regsOkB Ti = true := by
  simp only [regsOkBH, Bool.and_eq_true] at h
  obtain ⟨hd, hk⟩ := h
  rw [Lvm6.V.regsOkB, hM.1, hM.2.1, hM.2.2, regAffB_regW6 _ hd, regAffB_regW6 _ hd, regAffB_regW6 _ hd, hk]
  rfl

end Lvm6.Gsp

end

-- New for lvm6 (WP V1c): the static guard of `V_S` (season 1's A24 pattern, `Lvm.Fin.VSg`, `subGF`): the facts about
-- the deployed typed instance that the kernel cannot evaluate are one closed Bool (`staticOk6`), evaluated by the
-- compiled `V` once per process; with it true the instance `inst6` is built from `staticOk6_sound`'s proof and `V_S`
-- runs the fast decision `F`; with it false every `S` proof is rejected. The guarded verifiers are equal
-- (`VSF6_eq`), whatever the guard's value.

/-!
# The static guard (A24, v6)

* `VSg b VS` (season 1's `Lvm.Fin.VSg`): `VS` when `b`, else `.ret false`.
* **`TyBase6`**: what the typed instance's owners supply from the exporter's definitions (at NODE3's lanes and
  LAY5's `bOf`): the instance `Ti`, the class table `P`, and its facts proved by construction.
* `tyLayOkB` (word by word, kept for `staticOk6_ref`) and **`tyLayOkRB`**, **`tyLayOkRB_sound`** (per region, given
  `MapsReg`): `TyLayOk` at run time, `StreamRegs6`'s witnesses given.
* **`staticOk6 B`** = `lay.okB Q && regsOkB && phiChk Q lay P && mbLinB6 && tyLayOkRB && oneB && mapsFitRB
  && nodeLayB3 && grdB && ksAliasChk.b && asmChk6.b` (NODE3, GRD, KSA, NODE5b), each run as a fast twin with a
  proved `_eq` (GSP's `okBX`, `regsOkBH`, `grdBX`, `ksAliasBH`, `asmB6H`; PHF's `phiChkG`; SU2's `nodeLayB3C`); its facts as named fields: `StaticOk6`, `Deployed6`,
  **`staticOk6_ok`**, `staticChk6`; **`staticOk6_sound`** (a corollary). No budget conjunct (decision 2026-11-23: no
  theorem read it; `V`'s time is the harness's cap and the timing gates; `PhiBudget` stays frozen, unused).
  `staticOk6_ref B budget` (development only, STARTUP F5): the guard as of NODE3c `bd9af9e3`. The class table is
  checked by ST-4's `phiChk` (rows of `Q`, `cancelChk`), its fact `PhiOk P.eval Q lay` by `phiChk_ok`. The layout
  check runs GSP's `okBX` (`okBX_eq`: `Lay.okB` and `noE3B`'s auxiliary rows).
* **`inst6 B h`**: the deployed `TyInst6` at a header, from the guard's proof `h`.
* `VSF6`/`VSspec6`: `V_S` with `F`, resp. ASM's `VSasm`, behind the guard; **`VSF6_eq`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`V_S` behind the guard `b`** (season 1's `Lvm.Fin.VSg`): `VS` when `b`, else reject. -/
def VSg (b : Bool) (VS : Digest → Digest → Proof → OProg Bool) : Digest → Digest → Proof → OProg Bool :=
  fun vk c π => if b then VS vk c π else OProg.ret false

theorem VSg_true (VS : Digest → Digest → Proof → OProg Bool) : VSg true VS = VS := rfl

theorem VSg_false (VS : Digest → Digest → Proof → OProg Bool) (vk c : Digest) (π : Proof) :
    VSg false VS vk c π = OProg.ret false := rfl

/-- **`TyLayOk` at run time**, with the witnesses of `StreamRegs6` (the `S_flat` and `σ` region bases) given. -/
def tyLayOkB (Ti : Ty.TInst6) (bs bg : ℕ) : Bool :=
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Ty.relayRounds, .sflat⟩]) &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, QD.sigLog, .sigma⟩]) &&
  (List.range (2 ^ Ty.relayRounds)).all (fun p => decide (Ti.sflatW (bs + p) = p)) &&
  (List.range (2 ^ QD.sigLog)).all (fun j => decide (Ti.sigmaW (bg + j) = QD.sB + j)) &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase Ti, 10, .pub⟩]) &&
  Ti.lay.yregs.all (fun r => decide (r.src ≠ .qlt))

theorem tyLayOkB_sound {Ti : Ty.TInst6} {bs bg : ℕ} (h : tyLayOkB Ti bs bg = true) : QD.TyLayOk Ti := by
  simp only [tyLayOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨bs, bg, h1, h2, fun p hp => h3 p hp, fun j hj => h4 j hj⟩, h5, fun r hr => h6 r hr⟩

/-- **The word `1` lies in a `one` region**, at run time (NODE3: was `TyBase6.one`). -/
def oneB (Ti : Ty.TInst6) : Bool := decide (Ti.src? Ti.lay.one = some .one)

theorem oneB_sound {Ti : Ty.TInst6} (h : oneB Ti = true) : Ti.src? Ti.lay.one = some .one := of_decide_eq_true h

/-- One word's region map lands in its commitment (`Ty.TInst6.MapsFit`'s case for `y`). -/
def mapOkB (Ti : Ty.TInst6) (L : Lvm.M3.Lay) (y : ℕ) : Bool :=
  match Ti.src? y with
  | some .com => decide (Ti.comW y < 2 ^ L.nuMain)
  | some .ks => decide (Ti.ksW y < 2 ^ L.nuMain)
  | some .sflat => decide (Ti.sflatW y < 2 ^ L.nuRec)
  | some .sigma => decide (Ti.sigmaW y < 2 ^ L.nuRec)
  | _ => true

/-- **`MapsFit` at run time** (NODE3: was `TyBase6.maps`): every word of every region. -/
def mapsFitB (Ti : Ty.TInst6) (L : Lvm.M3.Lay) : Bool :=
  Ti.lay.yregs.all fun r ↦ (List.range (2 ^ r.log)).all fun j ↦ mapOkB Ti L (r.base + j)

theorem mapsFitB_sound {Ti : Ty.TInst6} {L : Lvm.M3.Lay} (h : mapsFitB Ti L = true) : Ti.MapsFit L := by
  intro y
  have key : mapOkB Ti L y = true ∨ Ti.src? y = none := by
    cases hs : Ti.src? y with
    | none => exact Or.inr rfl
    | some s =>
      left
      unfold Ty.TInst6.src? at hs
      obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hs
      have hp := List.find?_some hr
      have hm := List.mem_of_find?_eq_some hr
      simp only [decide_eq_true_eq] at hp
      simp only [mapsFitB, List.all_eq_true, List.mem_range] at h
      have := h r hm (y - r.base) (by omega)
      rwa [show r.base + (y - r.base) = y by omega] at this
  rcases key with hk | hk
  · unfold mapOkB at hk
    split at hk <;> rename_i heq <;> simp only [heq] <;> simp_all
  · simp only [hk]


/-- **`MapsFit` per region** (STARTUP ST-2, coordinator's decision 1): a `com`/`S_flat`/`σ′` region's target and size
fit the commitment (its words map affinely, `MapsReg`, `regW6_affine`); a `KS` region word by word. -/
def mapsFitRB (Ti : Ty.TInst6) (L : Lvm.M3.Lay) : Bool :=
  Lvm6.Node.Dep.yDisjB Ti.lay.yregs && Ti.lay.yregs.all fun r ↦
    match r.src with
    | .com => decide (Lvm6.Node.Dep.regTgt Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuMain)
    | .sflat => decide (Lvm6.Node.Dep.regTgt Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuRec)
    | .sigma => decide (Lvm6.Node.Dep.regTgt Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuRec)
    | .ks => (List.range (2 ^ r.log)).all fun j ↦ decide (Ti.ksW (r.base + j) < 2 ^ L.nuMain)
    | _ => true

theorem mapsFitRB_sound {Ti : Ty.TInst6} {L : Lvm.M3.Lay} (hM : Lvm6.Node.Dep.MapsReg Ti)
    (h : mapsFitRB Ti L = true) : Ti.MapsFit L := by
  simp only [mapsFitRB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hd, hr⟩ := h
  refine mapsFitB_sound (List.all_eq_true.mpr fun r hrm ↦ List.all_eq_true.mpr fun j hj ↦ ?_)
  have hj' : j < 2 ^ r.log := List.mem_range.mp hj
  have hsrc := Lvm6.Node.Dep.src?_of_mem hd hrm (y := r.base + j) ⟨by omega, by omega⟩
  have hR := hr r hrm
  unfold mapOkB
  rw [hsrc]
  rcases hs : r.src with _ | _ | _ | _ | _ | _ | _ <;> simp only [hs] at hR ⊢
  · rw [hM.1, Lvm6.Node.Dep.regW6_affine _ hd hrm hs hj']
    simp only [decide_eq_true_eq] at hR ⊢
    show Lvm6.Node.Dep.regTgt Ti.lay r + j < _
    omega
  · rw [hM.2.1, Lvm6.Node.Dep.regW6_affine _ hd hrm hs hj']
    simp only [decide_eq_true_eq] at hR ⊢
    show Lvm6.Node.Dep.regTgt Ti.lay r + j < _
    omega
  · rw [hM.2.2, Lvm6.Node.Dep.regW6_affine _ hd hrm hs hj']
    simp only [decide_eq_true_eq] at hR ⊢
    show Lvm6.Node.Dep.regTgt Ti.lay r + j < _
    omega
  · exact List.all_eq_true.mp hR j hj

/-- **`TyLayOk` per region** (STARTUP ST-2): the regions disjoint, the `S_flat`/`σ`/`PUB` regions as `TyLayOk`
names them, no `QLT` region; the words of the `S_flat` and `σ` regions follow from `MapsReg` (`regW6_affine`),
no loop over their `2^18 + 2^11` words. -/
def tyLayOkRB (Ti : Ty.TInst6) (bs bg : ℕ) : Bool :=
  Lvm6.Node.Dep.yDisjB Ti.lay.yregs &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Ty.relayRounds, .sflat⟩]) &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, QD.sigLog, .sigma⟩]) &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase Ti, 10, .pub⟩]) &&
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]) &&
  Ti.lay.yregs.all (fun r => decide (r.src ≠ .qlt))

theorem tyLayOkRB_sound {Ti : Ty.TInst6} {bs bg : ℕ} (hM : Lvm6.Node.Dep.MapsReg Ti) (h : tyLayOkRB Ti bs bg = true) :
    QD.TyLayOk Ti := by
  simp only [tyLayOkRB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h5⟩, _hcom⟩, h6⟩ := h
  have hr1 : (⟨bs, Ty.relayRounds, .sflat⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs :=
    (List.mem_filter.mp (h1 ▸ List.mem_singleton_self _)).1
  have hr2 : (⟨bg, QD.sigLog, .sigma⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs :=
    (List.mem_filter.mp (h2 ▸ List.mem_singleton_self _)).1
  refine ⟨⟨bs, bg, h1, h2, fun p hp => ?_, fun j hj => ?_⟩, h5, fun r hr => h6 r hr⟩
  · rw [hM.2.1]
    exact (Lvm6.Node.Dep.regW6_affine _ hd hr1 rfl hp).trans (Nat.zero_add p)
  · rw [hM.2.2]
    exact Lvm6.Node.Dep.regW6_affine _ hd hr2 rfl hj

/-- **The stream and signature regions** (named, for NODE5b's readers): the regions disjoint, the `S_flat` region at
`bs`, the `σ` region at `bg`, and the single `com` region `⟨0, 20, .com⟩`. -/
structure StreamRegsAt6 (Ti : Ty.TInst6) (bs bg : ℕ) : Prop where
  disj : Lvm6.Node.Dep.yDisjB Ti.lay.yregs = true
  sflat : (⟨bs, Ty.relayRounds, .sflat⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs
  sigma : (⟨bg, QD.sigLog, .sigma⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs
  com : Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]

theorem tyLayOkRB_regs {Ti : Ty.TInst6} {bs bg : ℕ} (h : tyLayOkRB Ti bs bg = true) : StreamRegsAt6 Ti bs bg := by
  simp only [tyLayOkRB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, -⟩, hcom⟩, -⟩ := h
  exact ⟨hd, (List.mem_filter.mp (h1 ▸ List.mem_singleton_self _)).1,
    (List.mem_filter.mp (h2 ▸ List.mem_singleton_self _)).1, hcom⟩

/-- **The deployed typed instance's base**: the instance and its class table, with the facts its owners prove by
construction (the exporter's definitions at NODE3's lanes and LAY5's `bOf`). -/
structure TyBase6 where
  Ti : Ty.TInst6
  P : PT
  /-- The witnesses of `StreamRegs6`: the bases of the `S_flat` and `σ` regions. -/
  bs : ℕ
  bg : ℕ
  /-- The word maps are region-affine by construction (`regW6`; NODE3, STARTUP ST-2). -/
  mapsReg : Lvm6.Node.Dep.MapsReg Ti

/-- **The runtime guard**: the layout of `Q`, the factored region claims, the class table against `Q`'s rows
(ST-4's `phiChk`, run as PHF's fused twin `phiChkG`; `phiChkG_eq`), the regions (`tyLayOkRB`, `mapsFitRB`: per region), the node's cells
(`nodeLayB3`, by SU2's equal `nodeLayB3C` with the deployed layout's pointer cache; GRD's `grdB`, KSA's
`ksAliasChk`), NODE5b's `asmChk6` (cell count, stream cells, `readd`). No budget
conjunct (decision of 2026-11-23). GSP: `ksAliasChk`, `asmChk6` run as their twins (`ksAliasBH_eq`, `asmB6H_eq`);
`Lay.okB` and `grdB` as `okBX` (`okBX_eq`: `okB` and `noE3B`'s auxiliary rows, walked once) and `grdBX`
(`grdB_of_grdBX`); `regsOkB` as `regsOkBH` (`regsOkB_of_regsOkBH`, given `MapsReg`). -/
def staticOk6 (B : TyBase6) : Bool :=
  Lvm6.Gsp.okBX B.Ti.lay B.Ti.Q && Lvm6.Gsp.regsOkBH B.Ti && phiChkG B.Ti.Q B.Ti.lay B.P &&
    tyLayOkRB B.Ti B.bs B.bg && oneB B.Ti && mapsFitRB B.Ti Ty.L6 &&
    Lvm6.Node.Dep.nodeLayB3C Lvm6.Node.LayQ.layR6 Lvm6.Node.LayQ.pS0 B.Ti &&
    Lvm6.Gsp.grdBX B.Ti (Lvm6.Node.Dep.cellPar6 B.bs B.bg) && Lvm6.Gsp.ksAliasBH B.Ti &&
    Lvm6.Gsp.asmB6H B.Ti

/-- **Development only (STARTUP F5)**: the guard as of NODE3c `bd9af9e3` (with its `budget` argument and the
word-by-word `tyLayOkB`), kept so that INT, R7 and the KATs run with a relaxed local `badge_start_s`; not
submittable. -/
def staticOk6_ref (B : TyBase6) (budget : Bool) : Bool :=
  B.Ti.lay.okB B.Ti.Q && regsOkB B.Ti && ptCheck B.P (Ty.entsE B.Ti.Q B.Ti.lay) &&
    budget && tyLayOkB B.Ti B.bs B.bg && oneB B.Ti && mapsFitRB B.Ti Ty.L6 && Lvm6.Node.Dep.nodeLayB3 B.Ti &&
    Lvm6.Node.Dep.grdB B.Ti (Lvm6.Node.Dep.cellPar6 B.bs B.bg) && (Lvm6.Node.Dep.ksAliasChk B.Ti).b

/-! ## The guard's facts as named fields (PF-1) -/

/-- **The node's deployed run-time facts** (PFW `NodeLay.Deployed`), one named field each. -/
structure Deployed6 (Ti : Ty.TInst6) (bs bg : ℕ) : Prop where
  pow : ∀ a ∈ Lvm6.Node.Dep.powAns, ∃ bw, Lvm.Q2.powBlk a.2 bw a.1 ∈ Ti.lay.aux
  cst : Ti.lay.cst = [(Lvm6.Node.Dep.zC, [0]), (Lvm6.Node.Dep.qtC, Lvm6.Q.qltData6 Lvm6.Node.P6 Lvm6.Node.Dep.lay6)]
  pub : ∀ l < 2 ^ 10, Ti.lay.cst? (Lvm6.Node.Dep.pbC + l) = none ∧
    Ti.lay.wordK (Lvm6.Node.Dep.pbC + l) = QD.pubBase Ti + l ∧ Ti.src? (QD.pubBase Ti + l) = some .pub
  noPub : (∀ j < 2 ^ 16, Ti.src? (Ti.lay.wordK (Lvm6.Node.Dep.sbC + j)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (Lvm6.Node.Dep.sgC + i)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (Lvm6.Node.Dep.dstC + i)) ≠ some .pub)
  bits : ∀ S ∈ Lvm6.Node.Dep.bitsSpecs6 Ti.lay, ∀ x < S.n, ∃ w, Lvm6.Node.Dep.boolBlk6 S w x ∈ Ti.lay.aux ∧
    Lvm6.Node.Dep.outBlk6 S w x ∈ Ti.lay.aux
  regCom : QC.RegAff Ti .com Ti.comW (Lvm6.Node.Dep.regsOf Ti.lay .com)
  regKs : QC.RegAff Ti .ks Ti.ksW (Lvm6.Node.Dep.regsOf Ti.lay .ks)
  grd : Lvm6.Node.Dep.GrdFacts Ti (Lvm6.Node.Dep.cellPar6 bs bg)
  ks : Lvm6.Node.Dep.KSAliasOk Ti

/-- **The static guard's facts** (PFW `StaticOk6`), one named field each. -/
structure StaticOk6 (B : TyBase6) : Prop where
  lay : B.Ti.lay.okB B.Ti.Q = true
  regs : regsOkB B.Ti = true
  /-- The class table against `Q`'s rows (ST-4; `phiChk_ok` gives `PhiOk`). -/
  phi : phiChk B.Ti.Q B.Ti.lay B.P = true
  tyLay : QD.TyLayOk B.Ti
  one : B.Ti.src? B.Ti.lay.one = some .one
  maps : B.Ti.MapsFit Ty.L6
  node : Deployed6 B.Ti B.bs B.bg
  /-- The stream and signature regions (from `tyLayOkRB`). -/
  streamRegs : StreamRegsAt6 B.Ti B.bs B.bg
  /-- NODE5b's assembly facts (`asmChk6`). -/
  asm : Lvm6.Node.Asm.AsmOk6 B.Ti

/-- **The guard's Bool gives its facts.** -/
theorem staticOk6_ok {B : TyBase6} (h : staticOk6 B = true) : StaticOk6 B := by
  simp only [staticOk6, Lvm6.Gsp.okBX_eq, phiChkG_eq,
    Lvm6.Node.Dep.nodeLayB3C_eq Lvm6.Node.LayQ.pS0_eq, Lvm6.Node.Dep.nodeLayB3, Lvm6.Node.Dep.nodeLayB,
    Lvm6.Gsp.ksAliasBH_eq, Lvm6.Gsp.asmB6H_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hax⟩, hreg⟩, hpt⟩, hty⟩, hone⟩, hmaps⟩,
    ⟨⟨⟨⟨⟨hpow, hqlt⟩, hpub⟩, hnp⟩, hbits⟩, hcc⟩⟩, hgrd⟩, hksa⟩, hasm⟩ := h
  have hcr := Lvm6.Node.Dep.ccRegsRB_sound B.mapsReg hcc
  exact ⟨hok, Lvm6.Gsp.regsOkB_of_regsOkBH B.mapsReg hreg, hpt, tyLayOkRB_sound B.mapsReg hty, oneB_sound hone, mapsFitRB_sound B.mapsReg hmaps,
    ⟨Lvm6.Node.Dep.powAuxInB_sound hpow, Lvm6.Node.Dep.qltCstB_sound hqlt,
      Lvm6.Node.Dep.pubCellsB_sound hok hpub, Lvm6.Node.Dep.noPubB_sound hok hnp,
      Lvm6.Node.Dep.bitsAuxInB_sound hbits, hcr.1, hcr.2, Lvm6.Node.Dep.grdB_sound hok (Lvm6.Gsp.grdB_of_grdBX hax hgrd),
      (Lvm6.Node.Dep.ksAliasChk B.Ti).sound hksa⟩, tyLayOkRB_regs hty, (Lvm6.Node.Asm.asmChk6 B.Ti).sound hasm⟩

/-- **The guard as a `Chk`** (PF-0): the Bool `staticOk6`, its facts `StaticOk6`. -/
def staticChk6 (B : TyBase6) : Lvm6.Node.Chk (StaticOk6 B) :=
  Lvm6.Node.Chk.ofBool (staticOk6 B) staticOk6_ok

/-- `staticOk6_sound` (a corollary of `staticOk6_ok`, kept until INT moves its consumers to the fields). -/
theorem staticOk6_sound {B : TyBase6} (h : staticOk6 B = true) :
    B.Ti.lay.okB B.Ti.Q = true ∧ regsOkB B.Ti = true ∧ phiChk B.Ti.Q B.Ti.lay B.P = true ∧
      QD.TyLayOk B.Ti ∧ B.Ti.src? B.Ti.lay.one = some .one ∧ B.Ti.MapsFit Ty.L6 ∧ Deployed6 B.Ti B.bs B.bg :=
  let o := staticOk6_ok h
  ⟨o.lay, o.regs, o.phi, o.tyLay, o.one, o.maps, o.node⟩

/-- The accumulator of a header, `phiVarsE` coordinates (padded or cut; a parsed header has exactly that many). -/
def accFix (x : Hdr) : List E2 × E2 :=
  ((x.accIn.1 ++ List.replicate Ty.phiVarsE 0).take Ty.phiVarsE, x.accIn.2)

theorem accFix_len (x : Hdr) : (accFix x).1.length = Ty.phiVarsE := by
  simp [accFix]

/-- **The deployed typed instance at a header** (public words `pwOf` of the header's bytes, accumulator `accFix`),
built from the guard's proof. -/
def inst6 (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) :
    Ty.TyInst6 :=
  ⟨B.Ti, QD.pwOf B.Ti (Lvm6.hdrBytes x), accFix x, ⟨(staticOk6_ok h).lay, (staticOk6_ok h).one⟩,
    (staticOk6_ok h).maps, accFix_len x⟩

/-- **`V_S` with the fast decision behind the guard.** -/
def VSF6 (B : TyBase6) (sh : Lvm6.Shape) : Digest → Digest → Proof → OProg Bool :=
  fun vk c π => if h : staticOk6 B = true then VS6 (toV sh) (F (inst6 B h) B.P sh) vk c π else OProg.ret false

/-- **ASM's `V_S` behind the guard** (the specified verifier). -/
noncomputable def VSspec6 (B : TyBase6) (sh : Lvm6.Shape) : Digest → Digest → Proof → OProg Bool :=
  fun vk c π => if h : staticOk6 B = true then VSasm (phasesV (inst6 B h)) sh vk c π else OProg.ret false

/-- **The guarded verifiers are equal**, for either value of the guard: off, both reject; on, `F_VS` with the
instance built from the guard's proof (`F_VS_phi`, `PhiOk` by `phiChk_ok`). `hMA` is the multiaffinity the fast opening needs (W1's `openSpecD`);
C1: on shapes with `P17`'s `M` (`hM`; PORT17 L1, was `P18`'s; `Lvm6CertMA.VSF6_eqP17` discharges both at `P17`). -/
theorem VSF6_eq (B : TyBase6) (sh : Lvm6.Shape) (hM : sh.M = P17.M)
    (hMA : ∀ h : staticOk6 B = true, MAOK (inst6 B h)) : VSF6 B sh = VSspec6 B sh := by
  funext vk c π
  unfold VSF6 VSspec6
  split
  · rename_i h
    exact F_VS_phi (inst6 B h) B.P (fun _ => (staticOk6_ok h).tyLay)
      (fun _ => phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi)
      (fun _ => (staticOk6_ok h).regs) (hMA h) sh hM vk c π
  · rfl

end Lvm6.V
