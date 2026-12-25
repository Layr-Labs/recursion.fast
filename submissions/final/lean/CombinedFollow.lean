import Lvm6VBRing
import PackedBundle0266
import Lvm6Inner4Rel
import Lvm6PhBTyCheck
import PackedBundle0250
import Lvm6XBOut
import PackedBundle0204

section BroadPackedBundle0273
section ScopeLvm6VTwBMA
-- Multiaffinity of the Step-16 `1-SP` phases (`M_32 = 21`, `liftTower`, `4×8` `Ring32`, `SP-NO-SEG0`, `Φ_both`).






set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring Lvm6.Tower32

theorem commitB_ma :
    RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
      ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine P17B.M (z.take P17B.M) y, eqClaim_multiaffine P17B.M (z.drop P17B.M) y'⟩

theorem ringPhaseB_ma (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6)
    (hfb : fb.Multiaffine sh.M) (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh fb st) := by
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ProgB.ringPhaseB
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    unfold ProgB.ringBodyB
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs => ?_) _
    refine RetAll.bind ?_
    unfold VerifierProgram.require
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOfBH_mleV sh.M fb st (ProgB.ringOutB1 cs) hfb hst')
    · trivial
  · trivial

end Lvm6

namespace Lvm6.V

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Tower32

/-- **The multiaffinity the fast Step-16 `1-SP` opening needs** (on `M_32 = 21` variables, zero `spLink`!). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  typed : ∀ x, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti0 (iB x).Ti1 (iB x).pwA (iB x).pwB (iB x).acc)
  frob : ∀ sp o, RetAll (fun fb : FrobBundle32 => fb.Multiaffine P17B.M) (ProgB.frobEndB sp o)
  ring : ∀ fb st, fb.Multiaffine P17B.M → (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B fb st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti0 (iB x).Ti1 o) where
  commit := commitB_ma
  typed := fun x => PhB.typedProgB_ma _ _ _ _ _
  frob := frobEndB_ma
  ring := ringPhaseB_ma P17B

end Lvm6.V

end ScopeLvm6VTwBMA

section ScopeLvm6XBInd
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): level 0's column counts (`100` cols = `50` `GF(2^32)` lanes),
-- layout (`2^36` heap), buffer bounds, and glue (`ncB0`, `grpsOKB0`, `layB0`, `numB0`, `glueDB0`).



set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.X

/-! ## Level 0's groups (`T0-3L-S6D4-Mid`, 64 `GF(2^32)` lanes = 128 columns) -/

/-- The columns of level 0's round `r` (`2, 4, 8, 16, 32, 64, 128`). -/
def ncB0 (r : ℕ) : ℕ := 2 * 2 ^ r

/-- **`GrpsOK` at shape B's level 0** inside a `≥ 2^36` heap (`5` groups). -/
theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [gsB0, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpB0] at hj ⊢; omega)) <;>
    simp only [grpB0] at hj <;> interval_cases j <;> decide +kernel

/-- **Level 0's layout facts** (`2^36` heap, height 25, 6 rounds, 128 columns). -/
theorem layB0 :
    XGB.ht6 0 + 1 ≤ 64 ∧ regs ≤ XGB.BD 0 ∧ fdEnd (XGB.BD 0) (XGB.ht6 0) < 2 ^ 64 ∧
      (XGB.ht6 0 + 1) * (XGB.ht6 0 + 1) ≤ 8 * 2 ^ XGB.ht6 0 ∧ dB 0 + 3 ≤ 2 ^ XGB.ht6 0 ∧
      fdEnd (XGB.BD 0) (XGB.ht6 0) ≤ XGB.colBD 0 ∧ 2 ^ XGB.ht6 0 ≤ XGB.strD 0 ∧ regs ≤ XGB.tbD 0 ∧ regs ≤ XGB.tSD 0 ∧
      XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 + 1 < XGB.BD 0 ∧ XGB.colBD 0 + XGB.strD 0 * 128 ≤ 2 ^ 36 := by
  decide +kernel

/-- **Level 0's buffers and tables** (`32 * 2^25 = 1,073,741,824` row words, `2^36` heap). -/
theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 25 0 6 k ≤ 2 ^ 36 ∧ XGB.wB6 0 + 1073741824 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 25 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 1073741824 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (gsB0.map GroupX.nr).sum = 6 ∧ 128 ≤ ncB0 6 := by
  decide +kernel

/-! ## The glue at level 0 -/

/-- **The glue at level 0**: from level 1's first 32 columns (`κ' = 12, ℓ' = 4`) and `F.hi 0` (6 scalars). -/
theorem glueDB0 (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 36 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ XGB.kapD 1 - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (XGB.colBD 1 + XGB.strD 1 * q + x)) Tc')
    (hhi : SclOK s.M (F.hi 0) 6 hv) :
    ColsRep (dB 0) (fun q x ↦ rdK (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1)
        (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M (XGB.colBD 0 + XGB.strD 0 * q + x)) (candC (XGB.kapD 0) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) →
        rd (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0)
          (XGB.strD 0)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M ∧
      (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := XGB.glueLay (i := 0) (by norm_num)
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hcw : XGB.wB6 0 ≤ XGB.colBD 0 := by decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 0 (by norm_num)
  simp only [Nat.zero_add, XGB.rndD] at g0 g1 g2 g3 g4 g5 g6 g7 g8 hA2
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := XGB.kapD 1) (ℓ' := 4) (ℓ := 6)
    (colB' := XGB.colBD 1) (str' := XGB.strD 1) (hA := F.hi 0) (colB := XGB.colBD 0) (str := XGB.strD 0)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := XGB.kapD 1); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + XGB.kapD 1) + 6 := by
    have := Nat.one_le_two_pow (n := XGB.kapD 0)
    simp only [dB, rndB] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

end Lvm6.XB

end ScopeLvm6XBInd
end BroadPackedBundle0273

section BroadCombinedChain
-- Composed specification of the Step-16 `1-SP` program `Lvm6.Subfield32.SpecB.progB`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `L₀ = 2527`, `J₀ = 4`, `SP-NO-SEG0` `frobEndB` (`G(2), E(31)`),
-- `Phi_both` (`tiPure4` + `tiLeaf4Copy1`), `4×8` `frobCombine` 13 draws, `Subfield32.low` on `ballDB`).







set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open scoped ENNReal

/-- The seam as a shape-indexed interface. -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of a two-circuit instance (lifted to `M_32 = 21`). -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 :=
  fun o ↦ PhB.claimsOnStackB i.Ti0 i.Ti1 o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- Membership in `Subfield32.low` on all `2^21` indices of a `GF(2^32)` stack `q32`. -/
def IsLowB (q32 : Stack) : Prop := ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low

/-- **A good Step-16 `1-SP` `GF(2^32)` stack**: `SGoodB` (`29/32` sponge rows) and `TStackB` (`Ti0` + `Ti1` + `Φ_both`). -/
def GoodPB (i : ProgB.InstB) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q32

/-- **What an accepting Step-16 `1-SP` history gives**: pinned, and a good candidate in `IDBc.cands`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧
    ∃ q32 ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, GoodPB i q32

/-- **The ring/opening facts**: a multiaffine claim on 21 vars tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 21 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.GWB cl h

theorem P17B_M : P17B.M = 21 := rfl
theorem P17B_L₀ : P17B.L₀ = 2527 := rfl

/-- **The pin, one commitment and both OOD claims tied** (`JT` for shape B's pair of claims). -/
def JTB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem jtB_append {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JTB c0 c1 h₀) :
    JTB c0 c1 (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    Lvm6.Subfield32.Deployed.TiedB.append l h.1 h.2.2⟩

theorem jt_ofB {c0 c1 : StackClaim6} {h : List Ev} (hj : JTB c0 c1 h) : ∃ W, firstWord h = some W := by
  have h1 := hj.2.1
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩
  · rw [hc] at h1; simp at h1
  · exact ⟨c.2.2, rfl⟩

open Classical in
/-- Lift any subsingleton (`L₀ = 1`) doom spec on finite `β` to a generic candidate family `C` under `G`. -/
private noncomputable def glueSubsingletonB {α : Type} {p : VerifierProgram α}
    {Pre' R' : Stack → Prop} {Post' : α → Stack → Prop} {Q : α → Prop} {ε : ℝ≥0∞}
    (H : ∀ {β : Type} [Finite β] (C' : List Ev → Set β), Stable C' → (∀ hh, (C' hh).ncard ≤ 1) →
      ∀ (stk : β → Stack),
        Spec p (Doomed C' fun q ↦ Pre' (stk q) ∧ R' (stk q))
          (fun out hh ↦ Q out ∧ Doomed C' (fun q ↦ Post' out (stk q) ∧ R' (stk q)) hh) ε 0 0)
    (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hsub : ∀ h, G h → (C h).Subsingleton) :
    Spec p (fun h ↦ G h ∧ Doomed C (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed C (fun q ↦ Post' out q ∧ R' q) h) ε 0 0 := by
  let F : ∀ S : Set Stack, Spec p
      (fun h ↦ S.Subsingleton ∧ Doomed (fun _ ↦ S) (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed (fun _ ↦ S) (fun q ↦ Post' out q ∧ R' q) h) ε 0 0 :=
    fun S ↦
      if hS : S.Subsingleton then
        haveI : Finite ↥S := hS.finite.to_subtype
        have hcard : ∀ _ : List Ev, (Set.univ : Set ↥S).ncard ≤ 1 := fun _ ↦ by
          rw [Set.ncard_univ, Nat.card_coe_set_eq]
          by_cases he : S = ∅
          · simp [he]
          · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
            have hEq : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hS hy hx⟩
            rw [hEq]; simp
        (H (fun _ ↦ (Set.univ : Set ↥S)) (fun _ _ _ ↦ rfl) hcard Subtype.val).mono
          (fun _ hp q _ hq ↦ hp.2 q.1 q.2 hq)
          (fun out _ hp ↦ ⟨hp.1, fun q hq hA ↦ hp.2 ⟨q, hq⟩ (Set.mem_univ _) hA⟩)
          le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono
    (fun h hp ↦ ⟨hp.1, hsub h hp.1, fun q hq hA ↦ hp.2 q hq hA⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq hA ↦ hp.2 q hq hA⟩) le_rfl le_rfl le_rfl

/-- The sponge phase on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def spongePhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec SPB.spongeBodyB
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ SPB.SGoodB q ∧ R q) h)
      (fun sp h ↦ (KBB.SpongeShapeB 12 sp ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands
          (fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
            (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧ R q) h) ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((glueSubsingletonB
      (fun C hst hcard stk ↦ SPB.spongeDoomB C hst hcard stk (fun q ↦ R (stk q)))
      Lvm6.Subfield32.Deployed.IDBc.cands
      Lvm6.Subfield32.Deployed.IDBc.pinned
      Lvm6.Subfield32.Deployed.IDBc.cands_append
      Lvm6.Subfield32.Deployed.IDBc.pinned_sub).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (SPB.spongeBodyB_noCommit h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

/-- The merged Direct-Frobenius end phase (`frobEndB`) on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def frobEndPhaseB (c0 c1 : StackClaim6)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) (R : Stack → Prop)
    (hlow : ∀ q, R q → IsLowB q) :
    Spec (ProgB.frobEndB sp o)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ (KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
            (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧
          PhB.wBitTrue q o.ry o.c0 o.c1 = o.wEval) ∧ R q) h)
      (fun fb h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ fb.Holds 21 q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((glueSubsingletonB
      (Pre' := fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
          (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧
        PhB.wBitTrue q o.ry o.c0 o.c1 = o.wEval)
      (R' := R)
      (Post' := fun fb q ↦ fb.Holds 21 q)
      (Q := fun _ ↦ True)
      (fun C hst hcard stk ↦
        (frobEndSpecB hst hcard sp hsp o hry stk (fun q ↦ R (stk q))
          (fun q hR ↦ hlow (stk q) hR)).mono
          (Pre' := Doomed C fun q ↦
            (KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 (stk q)))
              (SPB.yOfB (Lvm6.Tower32.unpackStack32 (stk q))) sp ∧
            PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R (stk q))
          (fun _ hd q hq ⟨⟨h1, h2, h3⟩, hR⟩ ↦ hd q hq ⟨⟨⟨h1.symm, h2.symm⟩, h3⟩, hR⟩)
          (fun _ _ hd ↦ ⟨trivial, hd⟩) le_rfl le_rfl le_rfl)
      Lvm6.Subfield32.Deployed.IDBc.cands
      Lvm6.Subfield32.Deployed.IDBc.pinned
      Lvm6.Subfield32.Deployed.IDBc.cands_append
      Lvm6.Subfield32.Deployed.IDBc.pinned_sub).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (frobEndB_noCommit sp o h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩) (fun _ _ hp ↦ ⟨hp.1.2, hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)

/-- The typed phase on `IDBc.cands`, framed with `JTB c₀ c₁`. -/
noncomputable def typedPhaseB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec (PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ R q) h)
      (fun out h ↦ (out.ry.length = Lvm.Typed.yVars ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands
          (fun q ↦ PhB.wBitTrue q out.ry out.c0 out.c1 = out.wEval ∧
            (∀ c ∈ tyOf i out, c.Holds 21 q) ∧ R q) h) ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedDoomB i.Ti0 i.Ti1 i.pwA i.pwB i.acc hs Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)
      (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)
      (fun _ hj ↦ jt_ofB hj)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append
      (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (Step-16 `1-SP` `doomChainB`). -/
noncomputable def doomChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  ((spongePhaseB c0 c1 (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ IsLowB q)).mono
    (fun _ hp ↦ ⟨hp.1, fun q hq ⟨hS, hT, _⟩ ↦ hp.2 q hq ⟨hS, hT⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sp ↦
  if hsp : KBB.SpongeShapeB 12 sp then
  (((typedPhaseB i hs c0 c1
      (fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
        (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧ IsLowB q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp ↦ ⟨hp.2, hp.1.2.mono fun _ ⟨hT, hSp, hL⟩ ↦ ⟨hSp, hT, hL⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : o.ry.length = Lvm.Typed.yVars ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  (((frobEndPhaseB c0 c1 sp hsp o hty.1
      (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) (fun _ h ↦ h.2)).retInv
    (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.2.mono fun _ ⟨⟨hSp, hW⟩, hTy, hL⟩ ↦ ⟨hW, hTy, hSp, hL⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((Spec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fb.Holds 21 q ∧ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) h ∧
        JTB c0 c1 h) ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      (((ringSpecBH P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty.2 c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono fun q hq ↦ by
            obtain ⟨⟨hfbQ, hst⟩, hlow⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfbQ,
              (fun c hc' ↦ hst c (by simp [hc'])), fun idx hidx ↦ hlow ⟨idx, hidx⟩⟩⟩,
          ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 21 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun h hp ↦ ⟨hp.2.2, fun q hq hclQ ↦
            hp.1.2 q hq ⟨hclQ, fun x ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty ⟨hp.1.1.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsp hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The good-candidate branch -/

theorem extB_append {i : ProgB.InstB} {h₀ : List Ev} (l : List Ev) (h : ExtB i h₀) : ExtB i (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1, by rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1]; exact h.2⟩

/-- `ExtB`, one commitment, both OOD claims tied. -/
def ExtTB (i : ProgB.InstB) (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ExtB i h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem extTB_append {i : ProgB.InstB} {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtTB i c0 c1 h₀) : ExtTB i c0 c1 (h₀ ++ l) :=
  ⟨extB_append l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
    Lvm6.Subfield32.Deployed.TiedB.append l h.1.1 h.2.2⟩

/-- A phase that commits nothing keeps `ExtTB`. -/
noncomputable def extTBSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (i : ProgB.InstB)
    (c0 c1 : StackClaim6) : Spec p (ExtTB i c0 c1) (fun _ h ↦ ExtTB i c0 c1 h) Params17BS.εIB_enn 0 0 :=
  ((specTriv p).frame (ExtTB i c0 c1) fun h₀ l hr h ↦ extTB_append (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section ChainG

variable (i : ProgB.InstB)

open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`ballDB_mem_low`). -/
noncomputable def extChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1) (ExtTB i c0 c1)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  (extTBSpec SPB.spongeBodyB SPB.spongeBodyB_noCommit i c0 c1).bind' fun sp ↦
  ((extTBSpec _ (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc) i c0 c1).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  (((extTBSpec _ (frobEndB_noCommit sp o) i c0 c1).retInv
    (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((Spec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 c1 h ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      (((ringSpecBHU P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0 c1) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 21 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun h hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          let hl := fun x : Fin (2 ^ 21) ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hl hcl).2 c0 (by simp), (hp.1.2 q hq hl hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtTB i c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomChainB i hs c0 c1 h0 h1).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainB i c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification of the Step-16 `1-SP` program** (`SIB` core). -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti0 (iB (hdrView P17B x)).Ti1 (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((Lvm6.Subfield32.Deployed.commitSpecB.retInv
      (fun c ↦ c.1.Multiaffine 21 ∧ c.2.Multiaffine 21) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if h0 : c.1.Multiaffine 21 ∧ c.2.Multiaffine 21 then
    (restSpecB (iB (hdrView P17B x)) hs c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
end BroadCombinedChain

section BroadCombinedFollow
-- Schedule conformance (`progB_follows`) and query-length bound (`progB_qlen`) for `Subfield32.SpecB.progB`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `ht = [25, 24, 24]`, `q = [22, 17, 13]`, `frobEndB` (`G(2), E(31)`),
-- `4×8` `frobCombine` 13 draws). Zero legacy 3L imports!



set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound

/-- Query counts per WHIR level of `P17B` (`[22, 17, 13]`). -/
def tPB16 (i : ℕ) : ℕ := ((levsB P17B).getD i default).t

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B P17B) =
    opsOf L (commitPartB P17B) ++ (opsOf L (spongePartB P17B) ++
      (opsOf L P17B.subT.typed ++ (opsOf L P17B.subT.bus ++
        (opsOf L (ringPartB P17B) ++ opsOf L (openPartB P17B))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc]

theorem commitB_ops : opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 25 32] ++ ((.rd :: List.replicate 42 .smp) ++ ([.rd] ++ ([.rd] ++ []))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)) := by
  rw [commitB_ops, Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The Step-16 `1-SP` program follows `sched6B P17B`** at `levsB P17B`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (Lvm6.Subfield32.SpecB.progB iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [opsB_split]
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  rw [show opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B) =
      [] ++ (opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B)) from rfl]
  exact Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun sp ↦
      Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _) fun o ↦
        Follows.bind' (frobEndB_follows _ sp o) fun fb ↦
          Follows.bind' (follows_require _) fun _ ↦
            Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦
              Lvm6.Subfield32.Deployed.whirPB_follows cl

theorem ladB_tB : Lvm6.Subfield32.Deployed.midB0L.L.t = tPB16 Lvm6.Subfield32.Deployed.midB0L.i ∧
    Lvm6.Subfield32.Deployed.midB1.L.t = tPB16 Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t = tPB16 2 := by
  decide +kernel

private theorem noOpn_rep (n : ℕ) (x : Op) (hx : ∀ i, x ≠ .opn i) : NoOpn (List.replicate n x) :=
  fun i hm ↦ hx i (List.eq_of_mem_replicate hm).symm

private theorem noOpn_grp (n : ℕ) : NoOpn (.rd :: List.replicate (n + 1) .smp) := fun i hm ↦ by
  rcases List.mem_cons.mp hm with h | h
  · cases h
  · have h' := List.eq_of_mem_replicate h; cases h'

private theorem noOpn_rounds : ∀ j, NoOpn (List.replicate j Lvm6.Whir.roundOps).flatten
  | 0 => fun _ h ↦ by cases h
  | j + 1 => fun i hm ↦ by
      rw [List.replicate_succ, List.flatten_cons, List.mem_append] at hm
      rcases hm with h | h
      · unfold Lvm6.Whir.roundOps at h; simp at h
      · exact noOpn_rounds j i h

/-- A two-point interface (`open-before-lam`) opens `t i` positions. -/
theorem qlen_tailP2 {t : ℕ → ℕ} {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m')
    (ht wd i TO TQ TLam nBind : ℕ) (rowBind : List (List K) → List E2) (vals)
    (hL : L.t = t i) : QLen t (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ TLam nBind rowBind vals) := by
  unfold Lvm6.Whir.tailP2
  exact QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (noOpn_grp _))
      fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
        ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩) fun _ ↦ trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (noOpn_grp _))
    fun _ ↦ trivial

theorem qlen_ladPS_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) (noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind _ ht) fun _ ↦ hrest _ _

theorem qlen_ladPS_finEIS {t : ℕ → ℕ} (TF TQ b : ℕ) (pl : Lvm6.Whir.PLv) (i κ ℓ h kq t' c : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht).Fv.t = t i)
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT TF ℓ) (noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs (2 ^ κ + ℓ)) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT TQ kq) (noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ trivial) fun _ ↦ trivial

theorem qlen_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    QLen tPB16 (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ladB_tB.2.2 w σ

/-- **The Step-16 `1-SP` opening opens `tPB16 i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB16 (Lvm6.Subfield32.Deployed.whirPB cl) :=
  qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ ladB_tB.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ ladB_tB.2.1
    (fun w σ ↦ qlen_finB w σ) _ _) _ _

theorem noOpn_partsB :
    noOpnB (opsOf (levsB P17B) (commitPartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) (KBB.spItemsB 12)) = true ∧
    noOpnB (opsOf (levsB P17B) subTB.typed) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.subT.bus) = true ∧
    noOpnB (opsOf (levsB P17B) (ringPartB P17B)) = true := by
  decide +kernel

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB16 ProgB.commitB :=
  qlenOf commitB_follows noOpn_partsB.1

theorem qlen_spongeB : QLen tPB16 SPB.spongeBodyB :=
  qlenOf (SPB.spongeBodyB_follows (levsB P17B)) noOpn_partsB.2.1

theorem qlen_typedB (Ti0 Ti1 : Ty.TInst6) (pwA pwB : ℕ → Lvm.FK) (acc : List E2 × E2) :
    QLen tPB16 (PhB.typedProgB Ti0 Ti1 pwA pwB acc) :=
  qlenOf (PhB.typedProgB_follows Ti0 Ti1 pwA pwB acc (levsB P17B)) noOpn_partsB.2.2.1

theorem qlen_frobEndB (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    QLen tPB16 (ProgB.frobEndB sp o) :=
  qlenOf (frobEndB_follows (levsB P17B) sp o) noOpn_partsB.2.2.2.1

theorem qlen_ringB (fb : Lvm6.Tower32.FrobBundle32) (st : List StackClaim6) :
    QLen tPB16 (ProgB.ringPhaseB P17B fb st) :=
  qlenOf (ringPhaseB_follows P17B (levsB P17B) fb st) noOpn_partsB.2.2.2.2

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

/-- **The Step-16 `1-SP` program's queries open `tPB16 i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB16 (Lvm6.Subfield32.SpecB.progB iB tyC x) := by
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  exact QLen.bind' qlen_commitB fun _ ↦ QLen.bind' qlen_spongeB fun _ ↦
    QLen.bind' (qlen_typedB _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_frobEndB _ _) fun _ ↦
      QLen.bind' (qlen_require _) fun _ ↦ QLen.bind' (qlen_ringB _ _) fun _ ↦ qlen_whirPB _

end Lvm6.Subfield32.Snd
end BroadCombinedFollow
