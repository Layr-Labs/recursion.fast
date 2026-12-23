import Lvm6PhBClaims
import PackedBundle0202
import PackedBundle0197
import PackedBundle0134Part2
import PackedBundle0200
import PackedBundle0259

section ScopeLvm6PhBSpecTy
-- Shape B typed phase at the stack level (`1-SP` `T0-3L-S6D4`: `M_32 = 21` `GF(2^32)`-words, `Φ_both` 44-var acc,
-- `W` 24-plane Direct-Frobenius): from doom of `TStackB` on `q32` to doom of `wBitTrue = wEval ∧ claimsOnStackB.Holds 21`.





set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 colOf colOf_getD)
open Lvm6.Inner4Ary.Ty2 (phiVarsBoth)
open Lvm6.Tower32 (unpackStack32)
open scoped ENNReal

/-! ## Candidate column of a `GF(2^32)` stack `q32` (`M_32 = 21`) -/

/-- Candidate `Column 21` of a `GF(2^32)` stack `q32`. -/
def toColBS (q32 : Lvm6.Stack) : Column 21 := colOf 21 q32

theorem outTrue_of_claimsB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok)
    (hB0 : RegBoundsOkB 0 Ti0) (hB1 : RegBoundsOkB 1 Ti1) (out : OutB) (hry : out.ry.length = yVars)
    (q32 : Lvm6.Stack)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval)
    (h : ∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 21 c q32) :
    OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) :=
  holds_regionTotalB_and_wBit Ti0 Ti1 pwA pwB hTi0 hTi1 hB0 hB1 out hry q32 (h _ List.mem_cons_self) hw

/-! ## The errors -/

/-- **Every group of the typed phase is admitted at one candidate**: `TErrsB` at `L₀ = 1`, `εI`, `T = 0`. -/
theorem errsB_at : TErrsB 1 Lvm6.Ty.εI 0 := by
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero, Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), zero_le⟩

/-! ## The relation on a `GF(2^32)` stack `q32` -/

/-- The static facts of a Step-16 `1-SP` two-circuit typed instance (`Ti0` Copy 0 `Pure4` + `Ti1` Copy 1 `Leaf4`). -/
structure StaticB (Ti0 Ti1 : TInst6) (acc : List E2 × E2) : Prop where
  ok0 : Ti0.Ok
  ok1 : Ti1.Ok
  accLen : acc.1.length = phiVarsBoth
  bounds0 : RegBoundsOkB 0 Ti0
  bounds1 : RegBoundsOkB 1 Ti1

/-- **The typed relation of shape B on a `GF(2^32)` stack `q32`**: both copies' wiring relations and `Φ_both` acc true. -/
def TStackB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2) (q32 : Lvm6.Stack) : Prop :=
  TGoodB Ti0 Ti1 pwA pwB (toColBS q32) ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc

section Spec

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of `GF(2^32)` stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti0 Ti1 acc) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) ∧ R q32) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 21) := toColBS '' S
  let R' : Column 21 → Prop := fun p ↦ ∃ q32 ∈ S, toColBS q32 = p ∧ R q32
  have hfin : S'.Finite := (hS.image toColBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toColBS)
  refine (typedSpecInB Ti0 Ti1 pwA pwB acc R' S' hcard hs.ok0 hs.ok1 hs.accLen errsB_at).mono
    (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD ↦ ⟨hD.1, fun q32 hqS hq ↦ hD.2 (toColBS q32) ⟨q32, hqS, rfl⟩ ⟨hq.1, q32, hqS, rfl, hq.2⟩⟩)
    le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨by rw [hq'p]; exact hA.1, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the `GF(2^32)` stack level**: on candidate sets fixed and subsingleton along `G`,
doom of `TStackB ∧ R` becomes doom of "`wBitTrue = out.wEval` ∧ `claimsOnStackB` hold ∧ R" with `out.ry.length = yVars`. -/
noncomputable def typedDoomB (hs : StaticB Ti0 Ti1 acc)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop)
    (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ Doomed C (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q32 ↦ wBitTrue q32 out.ry out.c0 out.c1 = out.wEval ∧
        (∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 21 c q32) ∧ R q32) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) ∧ R q32) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti0 Ti1 pwA pwB acc hs R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp ↦ ⟨hp.1, fun q32 hq hA ↦ hp.2 q32 hq
      ⟨outTrue_of_claimsB Ti0 Ti1 pwA pwB hs.ok0 hs.ok1 hs.bounds0 hs.bounds1 out hp.1 q32
        hA.1 hA.2.1, hA.2.2⟩⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB

end ScopeLvm6PhBSpecTy

section ScopeLvm6PhBProg
-- Shape B header public words (`1-SP`: Copy 0 = `Pure4` with 44-var `accIn`, Copy 1 = `Leaf4` with `leafStmtF x.h x.n`).


set_option autoImplicit false

namespace Lvm6.PhB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6)
open Lvm6.Inner4Ary.Ty2 (pwCopy0 pwCopy1)

/-- Convert an `E2` scalar to its two `FK` words `(re, im)`. -/
def e2WordsFK (z : E2) : List FK := [FK.ofBF64 z.re, FK.ofBF64 z.im]

/-- 90 `FK` words of a 44-var `Φ_both` accumulator `(acc.1, acc.2)`. -/
def accWordsOf44 (acc : List E2 × E2) : List FK :=
  ((List.range 44).flatMap fun i ↦ e2WordsFK (acc.1.getD i 0)) ++ e2WordsFK acc.2

/-- Copy 0 (`Pure4`) public words: `PUB[1] = 1`, `PUB[7..10] = x.c'`, `PUB[11..14] = x.vk`, `PUB[15..104] = x.accIn`. -/
def pwAOf (Ti0 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy0 true x.c' x.vk (accWordsOf44 x.accIn) (Lvm6.QD.pubBase Ti0)

/-- Copy 1 (`Leaf4`) public words: `PUB[1] = 1`, `PUB[7..10] = leafStmtF x.h x.n`, `PUB[11..14] = x.vk`. -/
def pwBOf (Ti1 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy1 (leafStmtF x.h x.n.toNat) x.vk (Lvm6.QD.pubBase Ti1)

end Lvm6.PhB

end ScopeLvm6PhBProg

section ScopeLvm6PhBSpecTyF
-- Shape B typed phase schedule, no-commit, and multiaffinity facts (`1-SP` `T0-3L-S6D4`: `M_32 = 21`,
-- `Φ_both` 44-var acc check, folded 21-rd wiring, `W` `E(1)` merged, `liftTower_multiaffine 20`).



set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Loop (Program)
open Lvm.Typed (xVars yVars Lay)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Read fp_e2Reads
  fp_e2Samples fp_e2Sample fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.Tower32 (liftTower_multiaffine)

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 2 .rd)

/-- The folded 21-round wiring over `Q0 ⊕ Q1`'s operations: `G(2)` (`γ`), 21 plain rounds, `E(1)` (`wEval`). -/
def wireOpsQ2B : List Op :=
  gOps ++ ((List.replicate yVars (rdOps 3)).flatten ++ [.rd])

/-- The direct `Φ_both` accumulator check's operations: empty (pure deterministic check). -/
def accOpsBoth : List Op := []

/-- **The Step-16 `1-SP` typed phases' operations** (`subTB.typed`). -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (wireOpsQ2B ++ accOpsBoth)

theorem typedOpsB_eq0 : typedOpsB = opsOf [] subTB.typed := by decide +kernel

theorem subTB_noLev : ∀ it ∈ subTB.typed, NoLev it = true := by decide +kernel

/-- **They are `subTB.typed`'s.** -/
theorem typedOpsB_eq (levs : List Lvm6.V.Lev) : typedOpsB = opsOf levs subTB.typed :=
  typedOpsB_eq0.trans (opsOf_noLev [] levs _ subTB_noLev)

/-! ## The phases -/

theorem fp_zeroProgQ2 : FollowsP (fun _ ↦ True) zeroProgQ2 zeroOpsQ2 := by
  unfold zeroProgQ2 zeroOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Samples gTau xVars2) (fun τ hτ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gZero 3 (by norm_num) (τ.map some) 0
  rw [List.length_map, hτ] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 2) (fun v _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun _ ↦ True) (rf.1, abc3 rf.2 v) trivial) rfl) (List.append_nil _)) rfl

theorem fp_wireSumQ2B (v : List E2) : FollowsP (fun _ ↦ True) (wireSumQ2B v) wireOpsQ2B := by
  unfold wireSumQ2B wireOpsQ2B
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Sample gGamma) (fun γ _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate yVars none) (Lvm6.Ty.wBatchE γ v)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq fp_e2Read
    (fun wEval _ ↦ fp_ret (P := fun _ ↦ True) (γ, rf, wEval) trivial) (List.append_nil _)) rfl

theorem follows_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    Follows (accProgBoth Q0 lay0 Q1 lay1 acc) accOpsBoth := by
  unfold accProgBoth accOpsBoth
  exact (FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) () trivial) rfl).follows

theorem nc_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    (accProgBoth Q0 lay0 Q1 lay1 acc).NoCommit := by
  unfold accProgBoth
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

/-- **`typedProgB` follows `subTB.typed`.** -/
theorem typedProgB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB Ti0 Ti1 pwA pwB acc) typedOpsB := by
  unfold typedProgB typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ ?_) rfl
  refine FollowsP.bind_eq (fp_wireSumQ2B z.2) (fun w _ ↦ ?_) rfl
  have hacc := FollowsP.ofFollows (follows_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc)
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
  refine FollowsP.bind_eq hacc (fun _ _ ↦ ?_) (List.append_nil _)
  exact fp_ret (P := fun _ : OutB ↦ True) _ trivial

theorem typedProgB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB Ti0 Ti1 pwA pwB acc) (opsOf levs subTB.typed) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB_fp Ti0 Ti1 pwA pwB acc).follows

theorem nc_zeroProgQ2 : zeroProgQ2.NoCommit := by
  unfold zeroProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Samples _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_wireSumQ2B (v : List E2) : (wireSumQ2B v).NoCommit := by
  unfold wireSumQ2B
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti0 Ti1 pwA pwB acc).NoCommit := by
  unfold typedProgB
  refine Lvm6.Ty.nc_bind nc_zeroProgQ2 fun z ↦ Lvm6.Ty.nc_bind (nc_wireSumQ2B z.2) fun w ↦ ?_
  have hacc := nc_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
  exact Lvm6.Ty.nc_bind hacc fun _ ↦ trivial

/-- **`typedProgB` commits nothing.** -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti0 Ti1 pwA pwB acc) :=
  fun _ _ hl ↦ (nc_typedProgB Ti0 Ti1 pwA pwB acc).reach_commits hl

/-! ## Multiaffinity (`M_32 = 21 = 20 + 1` via `liftTower_multiaffine 20`) -/

/-- **The typed stack claim of shape B is multiaffine on `M_32 = 21` vars.** -/
theorem typedProgB_ma :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti0 Ti1 o, c.Multiaffine 21) (typedProgB Ti0 Ti1 pwA pwB acc) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.mem_singleton] at hc
  subst hc
  exact liftTower_multiaffine 20 _
    ((((isMA_regClaimB Ti0 Ti1 .com _ _ _ 0 20).add (isMA_regClaimB Ti0 Ti1 .sflat _ _ _ 0 20)).add
      (isMA_regClaimB Ti0 Ti1 .sigma _ _ _ 0 20) |>.add (isMA_regClaimB Ti0 Ti1 .ks _ _ _ 0 20)).multiaffine)

end Lvm6.PhB

end ScopeLvm6PhBSpecTyF

section ScopeLvm6NodeBGood
-- Shape B node relation `Good_B` (`1-SP` `T0-3L-S6D4`: `M_32 = 21` `GF(2^32)`-stack `q32`,
-- Copy 0 = `Pure4` (`tiPure4`) + Copy 1 = `Leaf4` (`tiLeaf4Copy1`), 44-var `Φ_both` acc check).




set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

/-- **The node relation of a Step-16 `1-SP` `GF(2^32)` stack `q32`** at parent header `x`:
`SGoodB q32` (`29/32` `SP-NO-SEG0` sponge), `TGoodB` (`Pure4 ⊕ Leaf4` wiring on `viewB`), and `AccOkBoth` (`Φ_both`). -/
def Good_B (x : Lvm6.Hdr) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧
    PhB.TGoodB tiPure4 tiLeaf4Copy1
      (PhB.pwAOf tiPure4 x) (PhB.pwBOf tiLeaf4Copy1 x) (PhB.toColBS q32) ∧
    PhB.AccOkBoth tiPure4.Q tiPure4.lay tiLeaf4Copy1.Q tiLeaf4Copy1.lay x.accIn

end Lvm6.NodeB

end ScopeLvm6NodeBGood
